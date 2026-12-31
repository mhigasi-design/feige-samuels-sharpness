/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0.
Extended with the finite-n Feige constant and its sharpness.
-/
module

public import Feige.Samuels.Sharpness
public import Feige.Calculus.HDelta

/-!
# Feige's finite-n constant (Ling, Corollary 1.3)

For independent nonnegative `Xᵢ` with `𝔼 Xᵢ ≤ 1` and `δ > 0`,
`inf P(S < 𝔼 S + δ) = min { δ/(1+δ), (1 - 1/(n+δ))ⁿ } =: c_{n,δ}`,
and the bound is attained. The two extremal examples are Ling's equal-means
Samuels constructions at the last and first indices.

The dimension-free identity `inf_{n ≥ 1} c_{n,δ} = min { δ/(1+δ), e⁻¹ }` is
also proved. Attainment for each fixed `n` is distinguished from the infimum
over `n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped Classical

namespace Samuels

noncomputable section

/-- The finite-n Feige constant `c_{n,δ}`. -/
def feigeC (n : ℕ) (δ : ℝ) : ℝ :=
  min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n)

lemma feige_pow_eq_exp_fD {k : ℕ} {δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ) :
    (1 - 1 / ((k : ℝ) + δ)) ^ k = exp (fD δ k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := rpow_eq_exp_fD (D := δ) (x := (k : ℝ)) (by linarith)
  rwa [rpow_natCast] at this

lemma card_filter_lt_fin {n : ℕ} (i : Fin n) :
    (univ.filter (· < i)).card = i.1 := by
  have : univ.filter (· < i) = Iio i := by
    ext j; simp [mem_Iio]
  rw [this, Fin.card_Iio]

lemma card_filter_ge_fin {n : ℕ} (i : Fin n) :
    (univ.filter (i ≤ ·)).card = n - i.1 := by
  have hsplit := card_filter_add_card_filter_not (s := univ) (· < i)
  have e : univ.filter (fun j : Fin n => ¬ j < i) = univ.filter (i ≤ ·) := by
    ext j; simp
  rw [e, card_filter_lt_fin, card_univ, Fintype.card_fin] at hsplit
  omega

lemma sum_one_filter_lt {n : ℕ} (i : Fin n) :
    ∑ k ∈ univ.filter (· < i), (1 : ℝ) = i.1 := by
  simp [sum_const, nsmul_eq_mul, card_filter_lt_fin]

/-- Equal-means Samuels candidates are the Feige powers. -/
lemma qS_one_eq_pow {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ) i =
      (1 - 1 / (((n - i.1 : ℕ) : ℝ) + δ)) ^ (n - i.1) := by
  unfold qS
  have hD : (n : ℝ) + δ - ∑ k ∈ univ.filter (· < i), (1 : ℝ) =
      ((n - i.1 : ℕ) : ℝ) + δ := by
    rw [sum_one_filter_lt, Nat.cast_sub (Nat.le_of_lt i.2)]
    ring
  have hcard := card_filter_ge_fin i
  have hconst : ∀ j ∈ univ.filter (i ≤ ·),
      (1 - (1 : ℝ) / ((n : ℝ) + δ - ∑ k ∈ univ.filter (· < i), (1 : ℝ))) =
        1 - 1 / (((n - i.1 : ℕ) : ℝ) + δ) := by
    intro j _
    rw [hD]
  rw [prod_congr rfl hconst, prod_const, hcard]

lemma one_le_n_sub_fin {n : ℕ} (i : Fin n) : 1 ≤ n - i.1 := by
  have : i.1 < n := i.2
  omega

lemma n_sub_fin_le {n : ℕ} (i : Fin n) : n - i.1 ≤ n :=
  Nat.sub_le _ _

/-- For `δ ≤ 1/2`, the Feige powers are increasing in the integer exponent. -/
lemma feige_pow_mono_of_le_half {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (1 - 1 / ((k : ℝ) + δ)) ^ k ≤ (1 - 1 / ((m : ℝ) + δ)) ^ m := by
  have hm : 1 ≤ m := hk.trans hkm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [feige_pow_eq_exp_fD hk hδ, feige_pow_eq_exp_fD hm hδ]
  refine exp_le_exp.mpr ?_
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  exact le_of_hasDerivAt_nonneg hkm' (continuousOn_fD (by linarith))
    (fun z hz => hasDerivAt_fD (by linarith [hz.1]))
    (fun z hz => fD'_nonneg hδ2 (by linarith [hz.1]) (by linarith [hz.1]))

/-- For `δ > 1/2`, the minimum of the Feige powers on `{1,…,n}` is at an endpoint. -/
lemma feige_pow_ge_endpoints_of_half_lt {δ : ℝ} (hδ : 0 < δ) (hδ2 : 1 / 2 < δ)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    min ((1 - 1 / ((1 : ℝ) + δ)) ^ 1) ((1 - 1 / ((n : ℝ) + δ)) ^ n) ≤
      (1 - 1 / ((k : ℝ) + δ)) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hpow1 : (1 - 1 / ((1 : ℝ) + δ)) ^ 1 = exp (fD δ 1) := by
    simpa using feige_pow_eq_exp_fD (k := 1) (by decide) hδ
  rw [hpow1, feige_pow_eq_exp_fD hn hδ, feige_pow_eq_exp_fD hk hδ]
  have hmin := min_endpoints_le_of_stationary (g := fD δ) (g' := fD' δ) (g'' := fD'' δ)
    (a := 1) (b := (n : ℝ)) (continuousOn_fD (by linarith))
    (fun z hz => hasDerivAt_fD (by linarith [hz.1]))
    (fun z hz => hasDerivAt_fD' (by linarith [hz.1]))
    (fun z hz hst => fD''_neg_of_stationary hδ2 hz.1.le hst) (k : ℝ) ⟨hk1, hkn'⟩
  have hexp : exp (min (fD δ 1) (fD δ n)) ≤ exp (fD δ k) :=
    exp_le_exp.mpr hmin
  have : exp (min (fD δ 1) (fD δ n)) = min (exp (fD δ 1)) (exp (fD δ n)) :=
    Monotone.map_min exp_monotone
  rwa [this] at hexp

lemma one_pow_feige {δ : ℝ} (_hδ : 0 < δ) :
    (1 - 1 / ((1 : ℝ) + δ)) ^ 1 = δ / (1 + δ) := by
  rw [pow_one]
  field_simp
  ring

/-- The minimum of the equal-means Samuels candidates is `c_{n,δ}`. -/
theorem min_qS_one_eq_feigeC {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    univ.inf' (univ_fin_nonempty hn)
        (qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ)) =
      feigeC n δ := by
  have hn1 : 1 ≤ n := hn
  apply le_antisymm
  · have hlast : qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ)
        ⟨n - 1, Nat.sub_lt hn (by decide)⟩ = δ / (1 + δ) := by
      rw [qS_one_eq_pow hδ]
      have hsub : n - (n - 1) = 1 := by omega
      simp only [hsub, Nat.cast_one]
      exact one_pow_feige hδ
    have hfirst : qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ) ⟨0, hn⟩ =
        (1 - 1 / ((n : ℝ) + δ)) ^ n := by
      rw [qS_one_eq_pow hδ]
      simp
    have hle1 := inf'_le (s := univ)
      (qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ))
      (mem_univ ⟨n - 1, Nat.sub_lt hn (by decide)⟩)
    have hle2 := inf'_le (s := univ)
      (qS (fun _ : Fin n => (1 : ℝ)) ((n : ℝ) + δ)) (mem_univ ⟨0, hn⟩)
    rw [hlast] at hle1
    rw [hfirst] at hle2
    exact le_min hle1 hle2
  · refine le_inf' _ _ ?_
    intro i _
    rw [qS_one_eq_pow hδ]
    set k := n - i.1
    have hk : 1 ≤ k := one_le_n_sub_fin i
    have hkn : k ≤ n := n_sub_fin_le i
    unfold feigeC
    rcases le_or_gt δ (1 / 2) with hδ2 | hδ2
    · have hmono := feige_pow_mono_of_le_half hδ hδ2 (k := 1) (m := k) (by decide) hk
      have hpow1 : (1 - 1 / (((1 : ℕ) : ℝ) + δ)) ^ 1 = δ / (1 + δ) := by
        simpa using one_pow_feige hδ
      have : δ / (1 + δ) ≤ (1 - 1 / ((k : ℝ) + δ)) ^ k := by
        rwa [hpow1] at hmono
      exact (min_le_left _ _).trans this
    · have hend := feige_pow_ge_endpoints_of_half_lt hδ hδ2 hn1 hk hkn
      have h1 : (1 - 1 / ((1 : ℝ) + δ)) ^ 1 = δ / (1 + δ) := one_pow_feige hδ
      rwa [h1] at hend

lemma monotone_one {n : ℕ} : Monotone (fun _ : Fin n => (1 : ℝ)) :=
  fun _ _ _ => le_rfl

lemma one_nonneg {n : ℕ} : ∀ _i : Fin n, (0 : ℝ) ≤ 1 := fun _ => zero_le_one

lemma sum_one_lt_n_add {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∑ _i : Fin n, (1 : ℝ) < (n : ℝ) + δ := by
  simp [sum_const, nsmul_eq_mul]
  linarith

/-- Finite-n Feige lower bound for exact means equal to 1. -/
theorem feige_finite_n_lower_mean_one {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : Fin n → Ω → ℝ) (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (X i)) (hmean : ∀ i, 𝔼[X i] = 1) :
    feigeC n δ ≤ (ℙ {ω | ∑ i, X i ω < (n : ℝ) + δ}).toReal := by
  have hlow := samuels_lower hn X (fun _ => (1 : ℝ)) ((n : ℝ) + δ)
    monotone_one one_nonneg (sum_one_lt_n_add hδ) hind hnn hint hmean
  rwa [min_qS_one_eq_feigeC hn hδ] at hlow

/-- Finite-n Feige lower bound for means at most 1. -/
theorem feige_finite_n_lower {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : Fin n → Ω → ℝ) (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (X i)) (hmean : ∀ i, 𝔼[X i] ≤ 1) :
    feigeC n δ ≤
      (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ}).toReal := by
  set m : Fin n → ℝ := fun i => ∫ ω, X i ω
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω + (1 - m i)
  have hg : ∀ i, Measurable fun x : ℝ => x + (1 - m i) := fun i =>
    measurable_id.add_const _
  have hindY : iIndepFun Y ℙ := hind.comp (fun i x => x + (1 - m i)) hg
  have hYnn : ∀ i ω, 0 ≤ Y i ω := fun i ω => by
    have := hmean i
    linarith [hnn i ω]
  have hintY : ∀ i, Integrable (Y i) ℙ := fun i =>
    (hint i).add (integrable_const (1 - m i))
  have hmeanY : ∀ i, 𝔼[Y i] = 1 := fun i => by
    simp only [Y]
    rw [integral_add (hint i) (integrable_const _), integral_const]
    simp [m, measureReal_def]
  have hE : 𝔼[fun ω' => ∑ i, X i ω'] = ∑ i, m i :=
    integral_finsetSum _ fun i _ => hint i
  have hevent :
      {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ} =
        {ω | ∑ i, Y i ω < (n : ℝ) + δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, hE]
    have hsum : ∑ i, (X i ω + (1 - m i)) = ∑ i, X i ω + ((n : ℝ) - ∑ i, m i) := by
      rw [sum_add_distrib, sum_sub_distrib]
      simp [sum_const, nsmul_eq_mul]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [hevent]
  exact feige_finite_n_lower_mean_one hn hδ Y hindY hYnn hintY hmeanY

/-- The last-index equal-means extremal family: one spike of size `1+δ` and
`n-1` deterministic ones. It attains `δ/(1+δ)`. -/
theorem feige_example_one_spike {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = 1) ∧
              (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ}).toReal =
                δ / (1 + δ) := by
  let i : Fin n := ⟨n - 1, Nat.sub_lt hn (by decide)⟩
  have hm0 := one_nonneg (n := n)
  have hlam := sum_one_lt_n_add (n := n) hδ
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
    samuels_qi_attained hm0 hlam i
  refine ⟨Ω, mΩ, ?_⟩
  letI := mΩ
  have hE : 𝔼[fun ω' => ∑ j, X j ω'] = (n : ℝ) := by
    have := hprob
    rw [integral_finsetSum _ fun j _ => hint j]
    simp [hmean, sum_const, nsmul_eq_mul]
  have hevent :
      {ω | ∑ j, X j ω - 𝔼[fun ω' => ∑ j, X j ω'] < δ} =
        {ω | ∑ j, X j ω < (n : ℝ) + δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hE]
    constructor <;> intro h <;> linarith
  refine ⟨hprob, X, hind, hnn, hint, hmean, ?_⟩
  rw [hevent, hatt.2, qS_one_eq_pow hδ]
  have hsub : n - i.1 = 1 := by simp [i]; omega
  simp only [hsub, Nat.cast_one]
  exact one_pow_feige hδ

/-- The first-index equal-means extremal family: every coordinate is a spike of
size `n+δ`. It attains `(1 - 1/(n+δ))ⁿ`. -/
theorem feige_example_all_spikes {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = 1) ∧
              (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ}).toReal =
                (1 - 1 / ((n : ℝ) + δ)) ^ n := by
  let i : Fin n := ⟨0, hn⟩
  have hm0 := one_nonneg (n := n)
  have hlam := sum_one_lt_n_add (n := n) hδ
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
    samuels_qi_attained hm0 hlam i
  refine ⟨Ω, mΩ, ?_⟩
  letI := mΩ
  have hE : 𝔼[fun ω' => ∑ j, X j ω'] = (n : ℝ) := by
    have := hprob
    rw [integral_finsetSum _ fun j _ => hint j]
    simp [hmean, sum_const, nsmul_eq_mul]
  have hevent :
      {ω | ∑ j, X j ω - 𝔼[fun ω' => ∑ j, X j ω'] < δ} =
        {ω | ∑ j, X j ω < (n : ℝ) + δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hE]
    constructor <;> intro h <;> linarith
  refine ⟨hprob, X, hind, hnn, hint, hmean, ?_⟩
  rw [hevent, hatt.2, qS_one_eq_pow hδ]
  simp [i]

/-- The finite-n constant is attained by whichever of the two examples is smaller. -/
theorem feige_finite_n_attained {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] ≤ 1) ∧
              (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ}).toReal =
                feigeC n δ := by
  unfold feigeC
  rcases le_total (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n) with h | h
  · obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
      feige_example_one_spike hn hδ
    refine ⟨Ω, mΩ, ?_⟩
    letI := mΩ
    refine ⟨hprob, X, hind, hnn, hint, fun i => (hmean i).le, ?_⟩
    rw [hatt, min_eq_left h]
  · obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
      feige_example_all_spikes hn hδ
    refine ⟨Ω, mΩ, ?_⟩
    letI := mΩ
    refine ⟨hprob, X, hind, hnn, hint, fun i => (hmean i).le, ?_⟩
    rw [hatt, min_eq_right h]

/-- Admissible Feige probabilities for a fixed `n` and `δ`. -/
def feigeProbSet (n : ℕ) (δ : ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] ≤ 1) ∧
              p = (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ}).toReal}

lemma feigeProbSet_bddBelow (n : ℕ) (δ : ℝ) : BddBelow (feigeProbSet n δ) := by
  refine ⟨0, ?_⟩
  intro p hp
  obtain ⟨Ω, mΩ, hprob, X, _, _, _, _, rfl⟩ := hp
  exact ENNReal.toReal_nonneg

lemma feigeProbSet_nonempty {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    (feigeProbSet n δ).Nonempty := by
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
    feige_finite_n_attained hn hδ
  exact ⟨feigeC n δ, Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt.symm⟩

/-- **Ling, Corollary 1.3, finite-n form.** The infimum equals `c_{n,δ}` and is a minimum. -/
theorem feige_finite_n_sInf {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    sInf (feigeProbSet n δ) = feigeC n δ := by
  apply le_antisymm
  · obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
      feige_finite_n_attained hn hδ
    exact csInf_le (feigeProbSet_bddBelow n δ)
      ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt.symm⟩
  · refine le_csInf (feigeProbSet_nonempty hn hδ) ?_
    intro p hp
    obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, rfl⟩ := hp
    letI := mΩ
    have := hprob
    exact feige_finite_n_lower hn hδ X hind hnn hint hmean

/-- The same finite-n bound, written with Ling's event `S < 𝔼 S + δ`. -/
theorem feige_finite_n_lower_paper {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : Fin n → Ω → ℝ) (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (X i)) (hmean : ∀ i, 𝔼[X i] ≤ 1) :
    feigeC n δ ≤
      (ℙ {ω | ∑ i, X i ω < 𝔼[fun ω' => ∑ i, X i ω'] + δ}).toReal := by
  have hevent :
      {ω | ∑ i, X i ω < 𝔼[fun ω' => ∑ i, X i ω'] + δ} =
        {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hevent]
  exact feige_finite_n_lower hn hδ X hind hnn hint hmean

/-! ### Upper-tail forms -/

lemma prob_lt_add_prob_ge {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {S : Ω → ℝ} (hS : AEMeasurable S ℙ) (lam : ℝ) :
    (ℙ {ω | S ω < lam}).toReal + (ℙ {ω | lam ≤ S ω}).toReal = 1 := by
  have hlt : ℙ {ω | S ω < lam} = Measure.map S ℙ (Set.Iio lam) :=
    (Measure.map_apply_of_aemeasurable hS measurableSet_Iio).symm
  have hge : ℙ {ω | lam ≤ S ω} = Measure.map S ℙ (Set.Ici lam) :=
    (Measure.map_apply_of_aemeasurable hS measurableSet_Ici).symm
  have hprob : IsProbabilityMeasure (Measure.map S ℙ) :=
    (Measure.isProbabilityMeasure_map_iff hS).mpr inferInstance
  have hcompl : Set.Ici lam = (Set.Iio lam)ᶜ := by
    ext x; simp [not_lt]
  rw [hlt, hge, hcompl, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]
  have hle : Measure.map S ℙ (Set.Iio lam) ≤ 1 := by
    have := hprob
    exact prob_le_one
  rw [ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one]
  ring

lemma aemeasurable_sum_of_integrable {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Ω → ℝ) (hint : ∀ i, Integrable (X i)) :
    AEMeasurable (fun ω => ∑ i, X i ω) ℙ :=
  (integrable_finsetSum univ fun i _ => hint i).aemeasurable

/-- Upper-tail form of Ling's Theorem 1.1 (Remark 1.2). -/
theorem samuels_upper_tail (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hmono : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam)
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
    (X : Fin n → Ω → ℝ) (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω)
    (hint : ∀ i, Integrable (X i)) (hmean : ∀ i, 𝔼[X i] = m i) :
    (ℙ {ω | lam ≤ ∑ i, X i ω}).toReal ≤
      1 - univ.inf' (univ_fin_nonempty hn) (qS m lam) := by
  have hlow := samuels_lower hn X m lam hmono hm0 hlam hind hnn hint hmean
  have hsum := aemeasurable_sum_of_integrable X hint
  have hpart := prob_lt_add_prob_ge hsum lam
  linarith

/-- Admissible upper-tail probabilities `P(∑ Xᵢ ≥ λ)`. -/
def samuelsUpperProbSet (n : ℕ) (m : Fin n → ℝ) (lam : ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = m i) ∧ p = (ℙ {ω | lam ≤ ∑ i, X i ω}).toReal}

/-- **Ling, Remark 1.2.** The upper-tail supremum equals `1 - minᵢ qᵢ`, and the
same extremal family that attains the lower-tail minimum attains this supremum. -/
theorem samuels_upper_tail_sSup (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hmono : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    sSup (samuelsUpperProbSet n m lam) =
      1 - univ.inf' (univ_fin_nonempty hn) (qS m lam) := by
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
    samuels_min_attained hn hm0 hlam
  have hmem : 1 - univ.inf' (univ_fin_nonempty hn) (qS m lam) ∈
      samuelsUpperProbSet n m lam := by
    refine ⟨Ω, mΩ, ?_⟩
    letI := mΩ
    have := hprob
    have hsum := aemeasurable_sum_of_integrable X hint
    have hpart := prob_lt_add_prob_ge hsum lam
    refine ⟨hprob, X, hind, hnn, hint, hmean, ?_⟩
    linarith
  have hbdd : BddAbove (samuelsUpperProbSet n m lam) := by
    refine ⟨1, ?_⟩
    intro p hp
    obtain ⟨Ω', mΩ', hprob', X', _, _, _, _, rfl⟩ := hp
    letI := mΩ'
    have := hprob'
    exact ENNReal.toReal_mono (by simp) prob_le_one
  apply le_antisymm
  · refine csSup_le ⟨_, hmem⟩ ?_
    intro p hp
    obtain ⟨Ω', mΩ', hprob', X', hind', hnn', hint', hmean', rfl⟩ := hp
    letI := mΩ'
    have := hprob'
    exact samuels_upper_tail hn hmono hm0 hlam X' hind' hnn' hint' hmean'
  · exact le_csSup hbdd hmem

/-! ### Dimension-free infimum over `n` -/

lemma tendsto_feige_pow {δ : ℝ} (_hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + δ)) ^ n) atTop (𝓝 (exp (-1))) := by
  let g : ℕ → ℝ := fun n => -1 / ((n : ℝ) + δ)
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * g n) atTop (𝓝 (-1)) := by
    have heq : (fun n : ℕ => (n : ℝ) * g n) =
        fun n : ℕ => -((n : ℝ) / ((n : ℝ) + δ)) := by
      ext n
      simp [g]
      ring
    rw [heq]
    exact (tendsto_natCast_div_add_atTop δ).neg
  refine (tendsto_one_add_pow_exp_of_tendsto hg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp [g]
  ring

lemma feigeC_ge_dimfree {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    min (δ / (1 + δ)) (exp (-1)) ≤ feigeC n δ := by
  unfold feigeC
  exact le_min (min_le_left _ _) (min_le_pow hδ hn)

lemma feigeC_one {δ : ℝ} (hδ : 0 < δ) : feigeC 1 δ = δ / (1 + δ) := by
  unfold feigeC
  have : (1 - 1 / (((1 : ℕ) : ℝ) + δ)) ^ 1 = δ / (1 + δ) := by
    simpa using one_pow_feige hδ
  rw [this, min_eq_left]
  have hpos : 0 < 1 + δ := by linarith
  have : δ / (1 + δ) < 1 := (div_lt_one hpos).mpr (by linarith)
  linarith [this]

/-- The set of finite-n Feige constants. -/
def feigeCSet (δ : ℝ) : Set ℝ :=
  {c | ∃ n : ℕ, 1 ≤ n ∧ c = feigeC n δ}

lemma feigeC_nonneg {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ feigeC n δ := by
  unfold feigeC
  refine le_min (div_nonneg hδ.le (by linarith)) (pow_nonneg ?_ _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 < (n : ℝ) + δ := by linarith
  have hpos : 0 < (n : ℝ) + δ := by linarith
  have : 1 / ((n : ℝ) + δ) < 1 := (div_lt_one hpos).mpr hden
  linarith

lemma feigeCSet_bddBelow {δ : ℝ} (hδ : 0 < δ) : BddBelow (feigeCSet δ) :=
  ⟨0, fun c ⟨n, hn, hc⟩ => by
    subst hc
    exact feigeC_nonneg hn hδ⟩

lemma feigeCSet_nonempty (δ : ℝ) : (feigeCSet δ).Nonempty :=
  ⟨feigeC 1 δ, 1, le_rfl, rfl⟩

lemma feigeC_eq_ratio_of_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hle : δ / (1 + δ) ≤ exp (-1)) : feigeC n δ = δ / (1 + δ) := by
  unfold feigeC
  refine min_eq_left ?_
  have hmin : min (δ / (1 + δ)) (exp (-1)) = δ / (1 + δ) := min_eq_left hle
  have := min_le_pow hδ hn
  rwa [hmin] at this

lemma eventually_feige_pow_lt_ratio {δ : ℝ} (hδ : 0 < δ)
    (hlt : exp (-1) < δ / (1 + δ)) :
    ∀ᶠ n : ℕ in atTop, (1 - 1 / ((n : ℝ) + δ)) ^ n < δ / (1 + δ) :=
  (tendsto_feige_pow hδ).eventually (eventually_lt_nhds hlt)

/-- **Ling, Corollary 1.3, equation (6).** The infimum over `n ≥ 1` of the
finite-n constants equals `min { δ/(1+δ), e⁻¹ }`. Each fixed `n` attains its own
`c_{n,δ}`; this identity is an infimum over `n`, and is not claimed to be attained
at a finite `n` when `e⁻¹ < δ/(1+δ)`. -/
theorem feigeCSet_sInf {δ : ℝ} (hδ : 0 < δ) :
    sInf (feigeCSet δ) = min (δ / (1 + δ)) (exp (-1)) := by
  apply le_antisymm
  · rcases le_or_gt (δ / (1 + δ)) (exp (-1)) with hle | hlt
    · rw [min_eq_left hle]
      have hmem : feigeC 1 δ ∈ feigeCSet δ := ⟨1, le_rfl, rfl⟩
      have := csInf_le (feigeCSet_bddBelow hδ) hmem
      rwa [feigeC_one hδ] at this
    · rw [min_eq_right hlt.le]
      refine ge_of_tendsto (tendsto_feige_pow hδ) ?_
      filter_upwards [eventually_feige_pow_lt_ratio hδ hlt, eventually_ge_atTop 1]
        with n hpow hn
      have hmem : feigeC n δ ∈ feigeCSet δ := ⟨n, hn, rfl⟩
      have hle' : sInf (feigeCSet δ) ≤ feigeC n δ :=
        csInf_le (feigeCSet_bddBelow hδ) hmem
      have heq : feigeC n δ = (1 - 1 / ((n : ℝ) + δ)) ^ n := by
        unfold feigeC
        exact min_eq_right hpow.le
      rwa [heq] at hle'
  · refine le_csInf (feigeCSet_nonempty δ) ?_
    intro c hc
    obtain ⟨n, hn, rfl⟩ := hc
    exact feigeC_ge_dimfree hn hδ

/-- When `δ/(1+δ) ≤ e⁻¹`, the dimension-free constant is attained already at `n = 1`. -/
theorem feige_dimfree_attained_of_ratio_le {δ : ℝ} (hδ : 0 < δ)
    (hle : δ / (1 + δ) ≤ exp (-1)) :
    feigeC 1 δ = min (δ / (1 + δ)) (exp (-1)) := by
  rw [feigeC_one hδ, min_eq_left hle]

/-- Admissible Feige probabilities, allowing the dimension `n` to vary. -/
def feigeProbSetAll (δ : ℝ) : Set ℝ :=
  {p | ∃ n : ℕ, 1 ≤ n ∧ p ∈ feigeProbSet n δ}

lemma feigeProbSetAll_bddBelow (δ : ℝ) : BddBelow (feigeProbSetAll δ) :=
  ⟨0, fun p ⟨n, _, hp⟩ => by
    obtain ⟨Ω, mΩ, _, _, _, _, _, _, rfl⟩ := hp
    exact ENNReal.toReal_nonneg⟩

lemma feigeProbSetAll_nonempty {δ : ℝ} (hδ : 0 < δ) : (feigeProbSetAll δ).Nonempty := by
  obtain ⟨p, hp⟩ := feigeProbSet_nonempty (n := 1) (by decide) hδ
  exact ⟨p, 1, le_rfl, hp⟩

/-- The infimum of `P(S < 𝔼 S + δ)` over every finite dimension equals the
dimension-free constant. For each fixed `n` the corresponding infimum is a minimum;
the infimum over `n` need not be attained when `e⁻¹` is the smaller value. -/
theorem feige_all_n_sInf {δ : ℝ} (hδ : 0 < δ) :
    sInf (feigeProbSetAll δ) = min (δ / (1 + δ)) (exp (-1)) := by
  apply le_antisymm
  · rw [← feigeCSet_sInf hδ]
    refine le_csInf (feigeCSet_nonempty δ) ?_
    intro c hc
    obtain ⟨n, hn, rfl⟩ := hc
    have hn0 : 0 < n := hn
    obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
      feige_finite_n_attained hn0 hδ
    have hmem : feigeC n δ ∈ feigeProbSetAll δ :=
      ⟨n, hn, Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt.symm⟩
    exact csInf_le (feigeProbSetAll_bddBelow δ) hmem
  · refine le_csInf (feigeProbSetAll_nonempty hδ) ?_
    intro p hp
    obtain ⟨n, hn, hp⟩ := hp
    have hn0 : 0 < n := hn
    have hlow : feigeC n δ ≤ p := by
      have := feige_finite_n_sInf hn0 hδ
      rw [← this]
      exact csInf_le (feigeProbSet_bddBelow n δ) hp
    exact (feigeC_ge_dimfree hn hδ).trans hlow

end

end Samuels

end
