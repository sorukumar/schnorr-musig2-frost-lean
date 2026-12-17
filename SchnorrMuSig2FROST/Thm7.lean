/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Tactic

/-!
# Theorem 7: RFC 9591 FROST Lagrange Interpolation & Threshold Signing Correctness

Proves `frost_lagrange_signing_correctness_proof`: establishes the exact equivalence between RFC 9591
Section 4.2 `derive_interpolating_value` (`frostLagrangeCoeff`) and Mathlib's `Lagrange.basis`,
proves non-vanishing for nonzero participant identifiers, exact Shamir secret reconstruction,
Lagrange moment identities, and exact RFC 9591 FROST signature-share verification and aggregation.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

lemma frostLagrangeCoeff_eq_basis_eval_zero {r : ℕ} [Fact (Nat.Prime r)]
    (S : Finset (ZMod r)) (i : ZMod r) :
    frostLagrangeCoeff S i = (Lagrange.basis S id i).eval 0 := by
  unfold frostLagrangeCoeff Lagrange.basis
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, id_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
  rw [show i - j = -(j - i) by ring, inv_neg, neg_mul_neg, div_eq_inv_mul]

lemma frostLagrangeCoeff_ne_zero {r : ℕ} [Fact (Nat.Prime r)]
    {S : Finset (ZMod r)} (hS0 : (0 : ZMod r) ∉ S) {i : ZMod r} (_hi : i ∈ S) :
    frostLagrangeCoeff S i ≠ 0 := by
  unfold frostLagrangeCoeff
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rcases mem_erase.mp hj with ⟨hji, hjS⟩
  have hj0 : j ≠ 0 := fun h => hS0 (h ▸ hjS)
  exact div_ne_zero hj0 (sub_ne_zero.mpr hji)

lemma frost_shamir_reconstruct {r t : ℕ} [Fact (Nat.Prime r)]
    {f : Polynomial (ZMod r)} (hf : f.degree < (t : WithBot ℕ))
    {S : Finset (ZMod r)} (hScard : S.card = t) :
    ∑ i ∈ S, frostLagrangeCoeff S i * f.eval i = f.eval 0 := by
  have hdeg : f.degree < (S.card : WithBot ℕ) := by simpa [hScard] using hf
  have hinterp := Lagrange.eq_interpolate (Set.injOn_id (S : Set (ZMod r))) hdeg
  have hev := congrArg (Polynomial.eval (0 : ZMod r)) hinterp
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, id_eq, frostLagrangeCoeff_eq_basis_eval_zero, mul_comm]

theorem frost_lagrange_signing_correctness_proof
    {r t : ℕ} [Fact (Nat.Prime r)] (_hr2 : 2 < r) (ht : 1 ≤ t)
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G)
    (f : Polynomial (ZMod r)) (hf : f.degree < (t : WithBot ℕ))
    (S : Finset (ZMod r)) (hScard : S.card = t) (hS0 : (0 : ZMod r) ∉ S) :
    (∀ i ∈ S, frostLagrangeCoeff S i = (Lagrange.basis S id i).eval 0 ∧ frostLagrangeCoeff S i ≠ 0) ∧
    (∑ i ∈ S, frostLagrangeCoeff S i * f.eval i = f.eval 0) ∧
    (∑ i ∈ S, frostLagrangeCoeff S i = 1) ∧
    (∀ m : ℕ, 1 ≤ m → m < t → ∑ i ∈ S, frostLagrangeCoeff S i * i ^ m = 0) ∧
    (∀ (d e_nonce ρ : ZMod r → ZMod r) (c : ZMod r),
      let D : ZMod r → G := fun i => (d i) • G₀; let E : ZMod r → G := fun i => (e_nonce i) • G₀
      let R : G := ∑ i ∈ S, (D i + (ρ i) • E i)
      let z : ZMod r → ZMod r := fun i => d i + ρ i * e_nonce i + frostLagrangeCoeff S i * f.eval i * c
      (∀ i ∈ S, (z i) • G₀ = (D i + (ρ i) • E i) + (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀)) ∧
      (∑ i ∈ S, z i) • G₀ = R + c • ((f.eval 0) • G₀)) ∧
    (∀ (D E : ZMod r → G) (ρ z : ZMod r → ZMod r) (c : ZMod r),
      (∀ i ∈ S, (z i) • G₀ = (D i + (ρ i) • E i) + (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀)) →
      (∑ i ∈ S, z i) • G₀ = (∑ i ∈ S, (D i + (ρ i) • E i)) + c • ((f.eval 0) • G₀)) := by
  have hrec : ∑ i ∈ S, frostLagrangeCoeff S i * f.eval i = f.eval 0 :=
    frost_shamir_reconstruct hf hScard
  have hagg : ∀ (D E : ZMod r → G) (ρ z : ZMod r → ZMod r) (c : ZMod r),
      (∀ i ∈ S, (z i) • G₀ = (D i + (ρ i) • E i) + (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀)) →
      (∑ i ∈ S, z i) • G₀ = (∑ i ∈ S, (D i + (ρ i) • E i)) + c • ((f.eval 0) • G₀) := by
    intro D E ρ z c hshare
    calc (∑ i ∈ S, z i) • G₀
        = ∑ i ∈ S, (z i) • G₀ := Finset.sum_smul
      _ = ∑ i ∈ S, ((D i + (ρ i) • E i) + (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀)) :=
          Finset.sum_congr rfl fun i hi => hshare i hi
      _ = (∑ i ∈ S, (D i + (ρ i) • E i)) + ∑ i ∈ S, (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ S, (D i + (ρ i) • E i)) + (∑ i ∈ S, c * (frostLagrangeCoeff S i * f.eval i)) • G₀ := by
          congr 1
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]
          congr 1
          ring
      _ = (∑ i ∈ S, (D i + (ρ i) • E i)) + c • ((f.eval 0) • G₀) := by
          congr 1
          rw [← Finset.mul_sum, hrec, mul_smul]
  refine ⟨?_, hrec, ?_, ?_, ?_, hagg⟩
  · intro i hi
    exact ⟨frostLagrangeCoeff_eq_basis_eval_zero S i, frostLagrangeCoeff_ne_zero hS0 hi⟩
  · have h1deg : (1 : Polynomial (ZMod r)).degree < (t : WithBot ℕ) := by
      rw [Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le zero_lt_one ht)
    simpa using frost_shamir_reconstruct h1deg hScard
  · intro m hm1 hmt
    have hmdeg : ((Polynomial.X : Polynomial (ZMod r)) ^ m).degree < (t : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hmt
    have h0 : ((Polynomial.X : Polynomial (ZMod r)) ^ m).eval 0 = 0 := by
      rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
    simpa [h0] using frost_shamir_reconstruct hmdeg hScard
  · intro d e_nonce ρ c D E R z
    have hshare : ∀ i ∈ S,
        (z i) • G₀ = (D i + (ρ i) • E i) + (frostLagrangeCoeff S i * c) • ((f.eval i) • G₀) := by
      intro i _
      dsimp only [z, D, E]
      rw [add_smul, add_smul, mul_smul, smul_smul]
      congr 1
      rw [show frostLagrangeCoeff S i * f.eval i * c = (frostLagrangeCoeff S i * c) * f.eval i by ring]
      exact mul_smul _ _ _
    exact ⟨hshare, hagg D E ρ z c hshare⟩

end SchnorrMuSig2FROST
