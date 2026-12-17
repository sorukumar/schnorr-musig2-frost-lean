/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Tactic

/-!
# Theorem 1: Unrandomized BIP-340 Batch Forgery Witness

Proves `bip340_unrandomized_batch_forgery_witness_proof`: over any `ZMod r`-module `G`
(for prime `r > 2`) and any nonzero `G₀ : G`, corrupting any two valid BIP-340 signatures by `(s₁+1, s₂-1)`
makes both fail individual verification (`D₁ = G₀ ≠ 0`, `D₂ = -G₀ ≠ 0`, `D₁ ≠ D₂`) while
unrandomized batch verification (`a₁ = a₂ = 1`) accepts unconditionally; also exhibits an explicit
unconditional 2-signature forgery witness.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

private lemma two_ne_zero_zmod {r : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) :
    (2 : ZMod r) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : ZMod r) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at hcast
  have hle : r ≤ 2 := Nat.le_of_dvd (by norm_num) hcast
  omega

theorem bip340_unrandomized_batch_forgery_witness_proof
    {r : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r)
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G) (hG₀ : G₀ ≠ 0) :
    (∀ (P₁ R₁ P₂ R₂ : G) (e₁ s₁ e₂ s₂ : ZMod r),
      bip340Defect G₀ P₁ R₁ e₁ s₁ = 0 → bip340Defect G₀ P₂ R₂ e₂ s₂ = 0 →
      let s₁' : ZMod r := s₁ + 1; let s₂' : ZMod r := s₂ - 1
      bip340Defect G₀ P₁ R₁ e₁ s₁' = G₀ ∧ bip340Defect G₀ P₂ R₂ e₂ s₂' = -G₀ ∧
      bip340Defect G₀ P₁ R₁ e₁ s₁' ≠ 0 ∧ bip340Defect G₀ P₂ R₂ e₂ s₂' ≠ 0 ∧
      bip340Defect G₀ P₁ R₁ e₁ s₁' ≠ bip340Defect G₀ P₂ R₂ e₂ s₂' ∧
      (s₁' + s₂') • G₀ = (R₁ + R₂) + (e₁ • P₁ + e₂ • P₂)) ∧
    (∃ (P R : Fin 2 → G) (e s : Fin 2 → ZMod r),
      (∀ i : Fin 2, bip340Defect G₀ (P i) (R i) (e i) (s i) ≠ 0) ∧
      bip340Defect G₀ (P 0) (R 0) (e 0) (s 0) = G₀ ∧ bip340Defect G₀ (P 1) (R 1) (e 1) (s 1) = -G₀ ∧
      (∑ i : Fin 2, s i) • G₀ = (∑ i : Fin 2, R i) + ∑ i : Fin 2, (e i) • P i) := by
  have hG₀_ne_neg : G₀ ≠ -G₀ := by
    intro h
    have h2 : (2 : ZMod r) • G₀ = 0 := by
      have hadd : G₀ + G₀ = 0 := by
        calc G₀ + G₀ = G₀ + (-G₀) := by rw [← h]
          _ = 0 := add_neg_cancel G₀
      rw [show (2 : ZMod r) = 1 + 1 by ring, add_smul, one_smul]
      exact hadd
    rcases smul_eq_zero.mp h2 with h2z | hG
    · exact two_ne_zero_zmod hr2 h2z
    · exact hG₀ hG
  constructor
  · intro P₁ R₁ P₂ R₂ e₁ s₁ e₂ s₂ h1 h2
    have hv1 : s₁ • G₀ = R₁ + e₁ • P₁ := sub_eq_zero.mp h1
    have hv2 : s₂ • G₀ = R₂ + e₂ • P₂ := sub_eq_zero.mp h2
    have hd1 : bip340Defect G₀ P₁ R₁ e₁ (s₁ + 1) = G₀ := by
      simp only [bip340Defect, add_smul, one_smul, hv1, add_sub_cancel_left]
    have hd2 : bip340Defect G₀ P₂ R₂ e₂ (s₂ - 1) = -G₀ := by
      simp only [bip340Defect, sub_smul, one_smul, hv2, sub_sub_cancel_left]
    refine ⟨hd1, hd2, ?_, ?_, ?_, ?_⟩
    · rw [hd1]; exact hG₀
    · rw [hd2]; exact neg_ne_zero.mpr hG₀
    · rw [hd1, hd2]; exact hG₀_ne_neg
    · have hsum : (s₁ + 1) + (s₂ - 1) = s₁ + s₂ := by ring
      rw [hsum, add_smul, hv1, hv2]
      abel
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun i => if i = 0 then (1 : ZMod r) else -1, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp [bip340Defect, hG₀]
      · simp [bip340Defect, neg_ne_zero.mpr hG₀]
    · simp [bip340Defect]
    · simp [bip340Defect]
    · simp [Fin.sum_univ_two]

end SchnorrMuSig2FROST
