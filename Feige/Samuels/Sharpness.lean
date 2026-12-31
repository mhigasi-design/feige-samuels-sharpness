/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0.
Extended with the sharpness/attainment half of Ling's Theorem 1.1.
-/
module

public import Feige.Samuels.Theorem11
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

/-!
# Samuels' conjecture: sharpness and attainment (Ling §2.3)

For each index `i`, Ling's candidate value
`qᵢ = ∏_{j ≥ i} (1 - mⱼ / Dᵢ)`, `Dᵢ = λ - ∑_{k < i} mₖ`,
is attained by the independent family
* `Xⱼ = mⱼ` deterministically for `j < i`;
* `Xⱼ = Dᵢ · Bernoulli(mⱼ / Dᵢ)` for `j ≥ i`.

The sample space is the finite cube `Fin n → Bool`, which carries no default
`MeasureSpace` instance, so a product of Bernoulli measures can be installed as
`volume`. Combined with `samuels_lower`, the infimum of `P(∑ Xⱼ < λ)` is a
minimum and equals `minᵢ qᵢ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped unitInterval

namespace Samuels

noncomputable section

open scoped Classical

variable {n : ℕ}

/-- Remaining mass at index `i`: `Dᵢ = λ - ∑_{k < i} mₖ`. -/
def samuelsD (m : Fin n → ℝ) (lam : ℝ) (i : Fin n) : ℝ :=
  lam - ∑ k ∈ univ.filter (· < i), m k

lemma qS_eq_prod_samuelsD (m : Fin n → ℝ) (lam : ℝ) (i : Fin n) :
    qS m lam i = ∏ j ∈ univ.filter (i ≤ ·), (1 - m j / samuelsD m lam i) :=
  rfl

lemma samuelsD_eq_tail (m : Fin n → ℝ) (lam : ℝ) (i : Fin n) :
    samuelsD m lam i =
      (lam - ∑ k, m k) + ∑ k ∈ univ.filter (i ≤ ·), m k := by
  unfold samuelsD
  have hsplit := sum_filter_add_sum_filter_not univ (· < i) m
  have e : univ.filter (fun j => ¬ j < i) = univ.filter (i ≤ ·) := by
    ext j; simp
  rw [e] at hsplit
  linarith

lemma samuelsD_pos {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) : 0 < samuelsD m lam i := by
  have hle : ∑ k ∈ univ.filter (· < i), m k ≤ ∑ k, m k :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hm0 k
  unfold samuelsD
  linarith

lemma mean_le_samuelsD {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) {i j : Fin n} (hij : i ≤ j) :
    m j ≤ samuelsD m lam i := by
  have htail : m j ≤ ∑ k ∈ univ.filter (i ≤ ·), m k :=
    single_le_sum (fun k _ => hm0 k) (mem_filter.mpr ⟨mem_univ j, hij⟩)
  have hδ : 0 < lam - ∑ k, m k := sub_pos.mpr hlam
  rw [samuelsD_eq_tail]
  linarith

lemma mean_div_samuelsD_nonneg {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) :
    0 ≤ m j / samuelsD m lam i :=
  div_nonneg (hm0 j) (samuelsD_pos hm0 hlam i).le

lemma mean_div_samuelsD_le_one {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) {i j : Fin n} (hij : i ≤ j) :
    m j / samuelsD m lam i ≤ 1 :=
  (div_le_one (samuelsD_pos hm0 hlam i)).mpr (mean_le_samuelsD hm0 hlam hij)

/-- Success probability of the `i`-th extremal family at coordinate `j`. -/
def extremalP (m : Fin n → ℝ) (lam : ℝ) (i j : Fin n) : ℝ :=
  if i ≤ j then m j / samuelsD m lam i else 0

lemma extremalP_nonneg {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) : 0 ≤ extremalP m lam i j := by
  unfold extremalP
  split_ifs with h
  · exact mean_div_samuelsD_nonneg hm0 hlam i j
  · exact le_rfl

lemma extremalP_le_one {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) : extremalP m lam i j ≤ 1 := by
  unfold extremalP
  split_ifs with h
  · exact mean_div_samuelsD_le_one hm0 hlam h
  · exact zero_le_one

/-- Bernoulli law of a Boolean coordinate with success probability `p`. -/
def bitLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨p, hp0, hp1⟩

instance bitLaw_isProbability (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bitLaw p hp0 hp1) := by
  unfold bitLaw
  infer_instance

lemma bool_false_true_univ : ({false, true} : Set Bool) = Set.univ := by
  ext b; cases b <;> simp

lemma bitLaw_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bitLaw p hp0 hp1 {false}).toReal = 1 - p := by
  have hfalse : MeasurableSet ({false} : Set Bool) := measurableSet_singleton _
  unfold bitLaw
  simpa [measureReal_def] using
    bernoulliMeasure_real_apply_of_notMem_of_mem (⟨p, hp0, hp1⟩ : I) hfalse
      (by simp) (by simp)

lemma bitLaw_pair_real (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bitLaw p hp0 hp1).real {false, true} = 1 := by
  rw [bool_false_true_univ, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Product of the Boolean Bernoulli laws of the `i`-th extremal family. -/
def extremalMeasure (m : Fin n → ℝ) (lam : ℝ) (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) : Measure (Fin n → Bool) :=
  Measure.pi fun j =>
    bitLaw (extremalP m lam i j) (extremalP_nonneg hm0 hlam i j)
      (extremalP_le_one hm0 hlam i j)

instance extremalMeasure_isProbability {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    IsProbabilityMeasure (extremalMeasure m lam hm0 hlam i) := by
  unfold extremalMeasure
  infer_instance

/-- The `i`-th extremal random variables on the Boolean cube. -/
def extremalX (m : Fin n → ℝ) (lam : ℝ) (i : Fin n) (j : Fin n)
    (ω : Fin n → Bool) : ℝ :=
  if j < i then m j else if ω j then samuelsD m lam i else 0

lemma measurable_extremalX (m : Fin n → ℝ) (lam : ℝ) (i j : Fin n) :
    Measurable (extremalX m lam i j) :=
  measurable_of_finite _

lemma extremalX_nonneg {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) (ω : Fin n → Bool) :
    0 ≤ extremalX m lam i j ω := by
  unfold extremalX
  split_ifs
  · exact hm0 j
  · exact (samuelsD_pos hm0 hlam i).le
  · exact le_rfl

lemma abs_extremalX_le {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) (ω : Fin n → Bool) :
    |extremalX m lam i j ω| ≤ max (m j) (samuelsD m lam i) := by
  have hnn := extremalX_nonneg hm0 hlam i j ω
  rw [abs_of_nonneg hnn]
  unfold extremalX
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _
  · exact (hm0 j).trans (le_max_left _ _)

lemma integrable_extremalX {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) :
    Integrable (extremalX m lam i j) (extremalMeasure m lam hm0 hlam i) :=
  Integrable.of_bound (measurable_extremalX m lam i j).aestronglyMeasurable
    (max (m j) (samuelsD m lam i))
    (Filter.Eventually.of_forall (abs_extremalX_le hm0 hlam i j))

lemma iIndepFun_extremalX {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    iIndepFun (extremalX m lam i) (extremalMeasure m lam hm0 hlam i) := by
  let f : Fin n → Bool → ℝ := fun j b =>
    if j < i then m j else if b then samuelsD m lam i else 0
  have hf : ∀ j, Measurable (f j) := fun _ => measurable_of_finite _
  have hX : extremalX m lam i = fun j ω => f j (ω j) := rfl
  rw [hX]
  unfold extremalMeasure
  exact iIndepFun_pi fun j => (hf j).aemeasurable

lemma integral_bitLaw_extremal {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) :
    ∫ b, (if j < i then m j else if b then samuelsD m lam i else 0)
        ∂bitLaw (extremalP m lam i j) (extremalP_nonneg hm0 hlam i j)
          (extremalP_le_one hm0 hlam i j) = m j := by
  by_cases hji : j < i
  · simp only [hji, ↓reduceIte, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
  · have hij : i ≤ j := le_of_not_gt hji
    have hpj : extremalP m lam i j = m j / samuelsD m lam i := by
      simp [extremalP, hij]
    have hD : samuelsD m lam i ≠ 0 := (samuelsD_pos hm0 hlam i).ne'
    simp only [hji, ↓reduceIte]
    unfold bitLaw
    rw [integral_bernoulliMeasure]
    simp [hpj]
    field_simp [hD]

lemma integral_extremalX {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i j : Fin n) :
    ∫ ω, extremalX m lam i j ω ∂extremalMeasure m lam hm0 hlam i = m j := by
  let μj := fun k =>
    bitLaw (extremalP m lam i k) (extremalP_nonneg hm0 hlam i k)
      (extremalP_le_one hm0 hlam i k)
  have hmp := measurePreserving_eval (μ := μj) j
  let f : Bool → ℝ := fun b =>
    if j < i then m j else if b then samuelsD m lam i else 0
  have hmeas : AEStronglyMeasurable f ((Measure.pi μj).map (Function.eval j)) := by
    rw [hmp.map_eq]
    exact (measurable_of_finite f).aestronglyMeasurable
  have hX : extremalX m lam i j = fun ω => f (ω j) := rfl
  rw [hX]
  unfold extremalMeasure
  change ∫ ω, f (ω j) ∂Measure.pi μj = m j
  rw [← integral_map (measurable_pi_apply j).aemeasurable hmeas, hmp.map_eq]
  exact integral_bitLaw_extremal hm0 hlam i j

lemma extremalX_prefix (m : Fin n → ℝ) (lam : ℝ) (i j : Fin n) (ω : Fin n → Bool)
    (hj : j < i) : extremalX m lam i j ω = m j := by
  simp [extremalX, hj]

lemma extremalX_tail (m : Fin n → ℝ) (lam : ℝ) (i j : Fin n) (ω : Fin n → Bool)
    (hj : i ≤ j) :
    extremalX m lam i j ω = if ω j then samuelsD m lam i else 0 := by
  have : ¬ j < i := not_lt.mpr hj
  simp [extremalX, this]

lemma extremal_sum (m : Fin n → ℝ) (lam : ℝ) (i : Fin n) (ω : Fin n → Bool) :
    ∑ j, extremalX m lam i j ω =
      ∑ j ∈ univ.filter (· < i), m j +
        samuelsD m lam i *
          ∑ j ∈ univ.filter (i ≤ ·), (if ω j then (1 : ℝ) else 0) := by
  have hsplit := sum_filter_add_sum_filter_not univ (· < i)
    (fun j => extremalX m lam i j ω)
  have e : univ.filter (fun j => ¬ j < i) = univ.filter (i ≤ ·) := by
    ext j; simp
  rw [e] at hsplit
  have hpref : ∑ j ∈ univ.filter (· < i), extremalX m lam i j ω =
      ∑ j ∈ univ.filter (· < i), m j := by
    apply sum_congr rfl
    intro j hj
    simp [extremalX, (mem_filter.mp hj).2]
  have htail : ∑ j ∈ univ.filter (i ≤ ·), extremalX m lam i j ω =
      samuelsD m lam i *
        ∑ j ∈ univ.filter (i ≤ ·), (if ω j then (1 : ℝ) else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hnj : ¬ j < i := not_lt.mpr (mem_filter.mp hj).2
    by_cases hω : ω j
    · simp [extremalX, hnj, hω]
    · simp [extremalX, hnj, hω]
  linarith

lemma count_nonneg (ω : Fin n → Bool) (s : Finset (Fin n)) :
    0 ≤ ∑ j ∈ s, (if ω j then (1 : ℝ) else 0) :=
  sum_nonneg fun j _ => by split_ifs <;> simp

lemma extremal_sum_lt_iff {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) (ω : Fin n → Bool) :
    ∑ j, extremalX m lam i j ω < lam ↔ ∀ j, i ≤ j → ω j = false := by
  have hD := samuelsD_pos hm0 hlam i
  rw [extremal_sum]
  have hlam' : lam = ∑ j ∈ univ.filter (· < i), m j + samuelsD m lam i := by
    unfold samuelsD; ring
  constructor
  · intro h j hj
    by_contra hne
    have htrue : ω j = true := Bool.eq_true_of_not_eq_false hne
    have hcount : (1 : ℝ) ≤
        ∑ k ∈ univ.filter (i ≤ ·), (if ω k then (1 : ℝ) else 0) := by
      have hle : (if ω j then (1 : ℝ) else 0) ≤
          ∑ k ∈ univ.filter (i ≤ ·), (if ω k then (1 : ℝ) else 0) :=
        single_le_sum (f := fun k => if ω k then (1 : ℝ) else 0)
          (fun k _ => by split_ifs <;> simp)
          (mem_filter.mpr ⟨mem_univ j, hj⟩)
      simpa [htrue] using hle
    have hmul : samuelsD m lam i ≤
        samuelsD m lam i *
          ∑ k ∈ univ.filter (i ≤ ·), (if ω k then (1 : ℝ) else 0) := by
      nlinarith [count_nonneg ω (univ.filter (i ≤ ·))]
    linarith
  · intro hall
    have hzero : ∑ j ∈ univ.filter (i ≤ ·), (if ω j then (1 : ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [hall j (mem_filter.mp hj).2]
    rw [hzero, mul_zero, add_zero]
    linarith

lemma extremal_event_eq {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    {ω : Fin n → Bool | ∑ j, extremalX m lam i j ω < lam} =
      Set.univ.pi fun j => if i ≤ j then ({false} : Set Bool) else Set.univ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h j
    split_ifs with hij
    · exact (extremal_sum_lt_iff hm0 hlam i ω).mp h j hij
    · trivial
  · intro h
    refine (extremal_sum_lt_iff hm0 hlam i ω).mpr ?_
    intro j hj
    simpa [hj] using h j

/-- **Ling §2.3, attainment of `qᵢ`.** The explicit independent family attains `qᵢ`. -/
theorem samuels_extremal_attains {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    (extremalMeasure m lam hm0 hlam i
        {ω | ∑ j, extremalX m lam i j ω < lam}).toReal = qS m lam i := by
  rw [extremal_event_eq hm0 hlam i]
  unfold extremalMeasure
  rw [Measure.pi_pi]
  rw [ENNReal.toReal_prod univ]
  have hcoord : ∀ j,
      ((bitLaw (extremalP m lam i j) (extremalP_nonneg hm0 hlam i j)
            (extremalP_le_one hm0 hlam i j))
          (if i ≤ j then ({false} : Set Bool) else Set.univ)).toReal =
        if i ≤ j then 1 - extremalP m lam i j else 1 := by
    intro j
    split_ifs with hij
    · exact bitLaw_false_toReal _ _ _
    · rw [measure_univ, ENNReal.toReal_one]
  simp_rw [hcoord]
  have hfilter :
      ∏ j, (if i ≤ j then 1 - extremalP m lam i j else 1) =
        ∏ j ∈ univ.filter (i ≤ ·), (1 - extremalP m lam i j) := by
    rw [prod_filter]
  rw [hfilter]
  unfold qS
  apply prod_congr rfl
  intro j hj
  have hij : i ≤ j := (mem_filter.mp hj).2
  simp [extremalP, hij, samuelsD]

/-- The infimum of `P(∑ Xᵢ < λ)` over independent nonnegative integrable families
with the prescribed means, realised on sample spaces in universe 0. The lower
bound itself holds in every universe. -/
def samuelsProbSet (n : ℕ) (m : Fin n → ℝ) (lam : ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = m i) ∧ p = (ℙ {ω | ∑ i, X i ω < lam}).toReal}

lemma samuelsProbSet_bddBelow (n : ℕ) (m : Fin n → ℝ) (lam : ℝ) :
    BddBelow (samuelsProbSet n m lam) := by
  refine ⟨0, ?_⟩
  intro p hp
  obtain ⟨Ω, mΩ, hprob, X, _, _, _, _, rfl⟩ := hp
  exact ENNReal.toReal_nonneg

/-- Install the extremal product measure as `volume` on the Boolean cube. -/
@[instance_reducible]
def extremalMeasureSpace (m : Fin n → ℝ) (lam : ℝ) (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) : MeasureSpace (Fin n → Bool) where
  volume := extremalMeasure m lam hm0 hlam i

lemma extremal_volume_eq {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    letI := extremalMeasureSpace m lam hm0 hlam i
    (ℙ : Measure (Fin n → Bool)) = extremalMeasure m lam hm0 hlam i :=
  rfl

theorem samuels_extremal_mem_probSet {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    qS m lam i ∈ samuelsProbSet n m lam := by
  refine ⟨Fin n → Bool, extremalMeasureSpace m lam hm0 hlam i, ?_⟩
  letI := extremalMeasureSpace m lam hm0 hlam i
  have hprob : IsProbabilityMeasure (ℙ : Measure (Fin n → Bool)) :=
    extremalMeasure_isProbability hm0 hlam i
  refine ⟨hprob, extremalX m lam i, ?_, extremalX_nonneg hm0 hlam i,
    fun j => integrable_extremalX hm0 hlam i j, ?_, ?_⟩
  · simpa [extremal_volume_eq hm0 hlam i] using iIndepFun_extremalX hm0 hlam i
  · intro j
    simpa [extremal_volume_eq hm0 hlam i] using integral_extremalX hm0 hlam i j
  · simpa [extremal_volume_eq hm0 hlam i] using
      (samuels_extremal_attains hm0 hlam i).symm

theorem samuelsProbSet_nonempty (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    (samuelsProbSet n m lam).Nonempty :=
  ⟨qS m lam ⟨0, hn⟩, samuels_extremal_mem_probSet hm0 hlam _⟩

lemma univ_fin_nonempty (hn : 0 < n) : (univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, mem_univ _⟩

/-- Every candidate `qᵢ` is attained, so the infimum is at most `minᵢ qᵢ`. -/
theorem samuels_sInf_le_min (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    sInf (samuelsProbSet n m lam) ≤ univ.inf' (univ_fin_nonempty hn) (qS m lam) := by
  obtain ⟨i, -, hi⟩ :=
    exists_mem_eq_inf' (s := univ) (univ_fin_nonempty hn) (qS m lam)
  rw [hi]
  exact csInf_le (samuelsProbSet_bddBelow n m lam)
    (samuels_extremal_mem_probSet hm0 hlam i)

/-- **Ling, Theorem 1.1, equality.** The infimum of `P(∑ Xᵢ < λ)` equals `minᵢ qᵢ`.
The matching lower bound is `samuels_lower`. -/
theorem samuels_sInf_eq_min (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hmono : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    sInf (samuelsProbSet n m lam) =
      univ.inf' (univ_fin_nonempty hn) (qS m lam) := by
  refine le_antisymm (samuels_sInf_le_min hn hm0 hlam) ?_
  refine le_csInf (samuelsProbSet_nonempty hn hm0 hlam) ?_
  intro p hp
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, rfl⟩ := hp
  letI := mΩ
  have := hprob
  exact samuels_lower hn X m lam hmono hm0 hlam hind hnn hint hmean

/-- The bound of Theorem 1.1 is attained: some admissible family realises `minᵢ qᵢ`. -/
theorem samuels_min_attained (hn : 0 < n) {m : Fin n → ℝ} {lam : ℝ}
    (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = m i) ∧
              (ℙ {ω | ∑ i, X i ω < lam}).toReal =
                univ.inf' (univ_fin_nonempty hn) (qS m lam) := by
  obtain ⟨i, -, hi⟩ :=
    exists_mem_eq_inf' (s := univ) (univ_fin_nonempty hn) (qS m lam)
  refine ⟨Fin n → Bool, extremalMeasureSpace m lam hm0 hlam i, ?_⟩
  letI := extremalMeasureSpace m lam hm0 hlam i
  have hprob : IsProbabilityMeasure (ℙ : Measure (Fin n → Bool)) :=
    extremalMeasure_isProbability hm0 hlam i
  refine ⟨hprob, extremalX m lam i, ?_, extremalX_nonneg hm0 hlam i,
    fun j => integrable_extremalX hm0 hlam i j, ?_, ?_⟩
  · simpa [extremal_volume_eq hm0 hlam i] using iIndepFun_extremalX hm0 hlam i
  · intro j
    simpa [extremal_volume_eq hm0 hlam i] using integral_extremalX hm0 hlam i j
  · have hatt := samuels_extremal_attains hm0 hlam i
    simpa [extremal_volume_eq hm0 hlam i, hi] using hatt

/-- Each individual candidate `qᵢ` is attained by Ling's explicit family. -/
theorem samuels_qi_attained {m : Fin n → ℝ} {lam : ℝ} (hm0 : ∀ i, 0 ≤ m i)
    (hlam : ∑ i, m i < lam) (i : Fin n) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ j ω, 0 ≤ X j ω) ∧ (∀ j, Integrable (X j)) ∧
            (∀ j, 𝔼[X j] = m j) ∧
              (∀ j, j < i → ∀ ω, X j ω = m j) ∧
                (ℙ {ω | ∑ j, X j ω < lam}).toReal = qS m lam i := by
  refine ⟨Fin n → Bool, extremalMeasureSpace m lam hm0 hlam i, ?_⟩
  letI := extremalMeasureSpace m lam hm0 hlam i
  have hprob : IsProbabilityMeasure (ℙ : Measure (Fin n → Bool)) :=
    extremalMeasure_isProbability hm0 hlam i
  refine ⟨hprob, extremalX m lam i, ?_, extremalX_nonneg hm0 hlam i,
    fun j => integrable_extremalX hm0 hlam i j, ?_, ?_, ?_⟩
  · simpa [extremal_volume_eq hm0 hlam i] using iIndepFun_extremalX hm0 hlam i
  · intro j
    simpa [extremal_volume_eq hm0 hlam i] using integral_extremalX hm0 hlam i j
  · intro j hj ω
    simp [extremalX, hj]
  · simpa [extremal_volume_eq hm0 hlam i] using samuels_extremal_attains hm0 hlam i

end

end Samuels

end
