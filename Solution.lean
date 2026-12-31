/-
Copyright 2026 Ming-Chih Kao. Licensed under the Apache License, Version 2.0;
see the LICENSE file at the root of this repository.
-/
module

public import Feige

/-!
# Solution

Proves the declarations stated in `Challenge.lean` from the proof development in `Feige/`:
the original lower bounds, and the sharpness, finite-n, and dimension-free statements added
for Ling's Theorem 1.1 and Corollary 1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace FeigeSamuels

theorem feige_general_delta {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (X : Fin n → Ω → ℝ) (μ δ : ℝ) (hμ : 0 < μ) (hδ : 0 < δ)
    (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω) (hint : ∀ i, Integrable (X i))
    (hmean : ∀ i, 𝔼[X i] ≤ μ) :
    min (δ / (1 + δ)) (Real.exp (-1)) ≤
      (ℙ {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ * μ}).toReal :=
  OMA.S_opg_sums_of_independent_random_variables_with_unbounded_variance.main_univ X μ δ hμ hδ hind hnn hint
    hmean

theorem samuels_lower {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] (X : Fin n → Ω → ℝ) (m : Fin n → ℝ) (lam : ℝ)
    (hmono : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam)
    (hind : iIndepFun X ℙ) (hnn : ∀ i ω, 0 ≤ X i ω) (hint : ∀ i, Integrable (X i))
    (hmean : ∀ i, 𝔼[X i] = m i) :
    univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩
        (fun i => ∏ j ∈ univ.filter (i ≤ ·), (1 - m j / (lam - ∑ k ∈ univ.filter (· < i), m k))) ≤
      (ℙ {ω | ∑ i, X i ω < lam}).toReal :=
  Samuels.samuels_lower hn X m lam hmono hm0 hlam hind hnn hint hmean

def samuelsProbSet (n : ℕ) (m : Fin n → ℝ) (lam : ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = m i) ∧ p = (ℙ {ω | ∑ i, X i ω < lam}).toReal}

lemma samuelsProbSet_eq (n : ℕ) (m : Fin n → ℝ) (lam : ℝ) :
    samuelsProbSet n m lam = Samuels.samuelsProbSet n m lam :=
  rfl

theorem samuels_sharp {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (lam : ℝ)
    (hmono : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    sInf (samuelsProbSet n m lam) =
      univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩
        (fun i => ∏ j ∈ univ.filter (i ≤ ·),
          (1 - m j / (lam - ∑ k ∈ univ.filter (· < i), m k))) := by
  rw [samuelsProbSet_eq]
  convert Samuels.samuels_sInf_eq_min hn hmono hm0 hlam
  rfl

theorem samuels_qi_attained {n : ℕ} (m : Fin n → ℝ) (lam : ℝ)
    (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) (i : Fin n) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ j ω, 0 ≤ X j ω) ∧ (∀ j, Integrable (X j)) ∧
            (∀ j, 𝔼[X j] = m j) ∧
              (∀ j, j < i → ∀ ω, X j ω = m j) ∧
                (ℙ {ω | ∑ j, X j ω < lam}).toReal =
                  ∏ j ∈ univ.filter (i ≤ ·),
                    (1 - m j / (lam - ∑ k ∈ univ.filter (· < i), m k)) := by
  simpa [Samuels.qS] using Samuels.samuels_qi_attained hm0 hlam i

theorem samuels_min_attained {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (lam : ℝ)
    (hm0 : ∀ i, 0 ≤ m i) (hlam : ∑ i, m i < lam) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] = m i) ∧
              (ℙ {ω | ∑ i, X i ω < lam}).toReal =
                univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩
                  (fun i => ∏ j ∈ univ.filter (i ≤ ·),
                    (1 - m j / (lam - ∑ k ∈ univ.filter (· < i), m k))) := by
  convert Samuels.samuels_min_attained hn hm0 hlam
  rfl

lemma feige_paper_event {n : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (X : Fin n → Ω → ℝ) (δ : ℝ) :
    {ω | ∑ i, X i ω < 𝔼[fun ω' => ∑ i, X i ω'] + δ} =
      {ω | ∑ i, X i ω - 𝔼[fun ω' => ∑ i, X i ω'] < δ} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

def feigeProbSet (n : ℕ) (δ : ℝ) : Set ℝ :=
  {p | ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] ≤ 1) ∧
              p = (ℙ {ω | ∑ i, X i ω < 𝔼[fun ω' => ∑ i, X i ω'] + δ}).toReal}

lemma feigeProbSet_eq (n : ℕ) (δ : ℝ) : feigeProbSet n δ = Samuels.feigeProbSet n δ := by
  ext p
  constructor
  · intro hp
    obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hp⟩ := hp
    refine ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, ?_⟩
    letI := mΩ
    rw [hp, feige_paper_event]
  · intro hp
    obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hp⟩ := hp
    refine ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, ?_⟩
    letI := mΩ
    rw [hp, feige_paper_event]

theorem feige_finite_n_sharp {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    sInf (feigeProbSet n δ) =
      min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n) := by
  rw [feigeProbSet_eq]
  simpa [Samuels.feigeC] using Samuels.feige_finite_n_sInf hn hδ

theorem feige_finite_n_attained {n : ℕ} (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Ω : Type) (mΩ : MeasureSpace Ω),
      letI := mΩ
      IsProbabilityMeasure (ℙ : Measure Ω) ∧
        ∃ X : Fin n → Ω → ℝ,
          iIndepFun X ℙ ∧ (∀ i ω, 0 ≤ X i ω) ∧ (∀ i, Integrable (X i)) ∧
            (∀ i, 𝔼[X i] ≤ 1) ∧
              (ℙ {ω | ∑ i, X i ω < 𝔼[fun ω' => ∑ i, X i ω'] + δ}).toReal =
                min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n) := by
  obtain ⟨Ω, mΩ, hprob, X, hind, hnn, hint, hmean, hatt⟩ :=
    Samuels.feige_finite_n_attained hn hδ
  refine ⟨Ω, mΩ, ?_⟩
  letI := mΩ
  refine ⟨hprob, X, hind, hnn, hint, hmean, ?_⟩
  rw [feige_paper_event, hatt]
  rfl

def feigeCSet (δ : ℝ) : Set ℝ :=
  {c | ∃ n : ℕ, 1 ≤ n ∧ c = min (δ / (1 + δ)) ((1 - 1 / ((n : ℝ) + δ)) ^ n)}

lemma feigeCSet_eq (δ : ℝ) : feigeCSet δ = Samuels.feigeCSet δ :=
  rfl

theorem feige_dimfree_sInf (δ : ℝ) (hδ : 0 < δ) :
    sInf (feigeCSet δ) = min (δ / (1 + δ)) (Real.exp (-1)) := by
  rw [feigeCSet_eq]
  exact Samuels.feigeCSet_sInf hδ

end FeigeSamuels
