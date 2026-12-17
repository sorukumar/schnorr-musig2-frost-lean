/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import SchnorrMuSig2FROST.Thm2
import Mathlib.Tactic

/-!
# Theorem 3: Zero Single-Error Acceptance, Unique Global Maximum at `m = 2`, Parity Oscillation, and `ZMod r` Separation

Proves `bip340_batch_zero_single_error_and_unique_max_proof`: corollaries of the
closed-form BIP-340 false-positive law for all odd primes `r > 2`, plus the separation
against sampling batch weights from `ZMod r` (including `0`).
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

theorem bip340_batch_zero_single_error_and_unique_max_proof
    {r : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) :
    bip340FPProb r 1 = 0 ∧ bip340FPProb r 2 = 1 / ((r : ℚ) - 1) ∧
    bip340FPProb r 3 = ((r : ℚ) - 2) / ((r : ℚ) - 1) ^ 2 ∧ bip340FPProb r 3 < 1 / (r : ℚ) ∧
    (∀ m : ℕ, 1 ≤ m → bip340FPProb r m ≤ 1 / ((r : ℚ) - 1)) ∧
    (∀ m : ℕ, 1 ≤ m → m ≠ 2 → bip340FPProb r m < 1 / ((r : ℚ) - 1)) ∧
    (∀ m : ℕ, 1 ≤ m → Odd m → bip340FPProb r m < 1 / (r : ℚ)) ∧
    (∀ m : ℕ, 2 ≤ m → Even m → 1 / (r : ℚ) < bip340FPProb r m) ∧
    (∀ k : ℕ, (hk : 2 ≤ k) →
      ∃ δ : Fin k → ZMod r, δ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩ = 0 ∧ (univ.filter (fun i : Fin k => δ i ≠ 0)).card = 1 ∧
        (((univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ =>
            bip340BatchSum (Nat.le_trans (Nat.le_succ 1) hk) δ a = 0)).card : ℚ) / (((r : ℚ) - 1) ^ (k - 1)) = 0) ∧
        (((univ.filter (fun a : Fin (k - 1) → ZMod r =>
            bip340BatchSumRaw (Nat.le_trans (Nat.le_succ 1) hk) δ a = 0)).card : ℚ) / ((r : ℚ) ^ (k - 1)) = 1 / (r : ℚ))) := by
  have hrQ : (2 : ℚ) < (r : ℚ) := by exact_mod_cast hr2
  have hr_pos : (0 : ℚ) < (r : ℚ) := by linarith
  have hr1_pos : (0 : ℚ) < (r : ℚ) - 1 := by linarith
  have hr1_gt1 : (1 : ℚ) < (r : ℚ) - 1 := by linarith
  have hrne : (r : ℚ) ≠ 0 := ne_of_gt hr_pos
  have hr1ne : (r : ℚ) - 1 ≠ 0 := ne_of_gt hr1_pos
  have hp1 : bip340FPProb r 1 = 0 := by
    simp [bip340FPProb]
  have hp2 : bip340FPProb r 2 = 1 / ((r : ℚ) - 1) := by
    unfold bip340FPProb
    norm_num
    field_simp [hrne, hr1ne]
    ring
  have hp3 : bip340FPProb r 3 = ((r : ℚ) - 2) / ((r : ℚ) - 1) ^ 2 := by
    unfold bip340FPProb
    norm_num
    field_simp [hrne, hr1ne]
    ring
  have hp3_lt : bip340FPProb r 3 < 1 / (r : ℚ) := by
    rw [hp3]
    rw [div_lt_div_iff₀ (pow_pos hr1_pos 2) hr_pos]
    nlinarith
  have hstrict : ∀ m : ℕ, 1 ≤ m → m ≠ 2 → bip340FPProb r m < 1 / ((r : ℚ) - 1) := by
    intro m hm hm2
    by_cases hm1 : m = 1
    · subst hm1; rw [hp1]; exact one_div_pos.mpr hr1_pos
    · have hm3 : 2 ≤ m - 1 := by omega
      have hq_pos : (0 : ℚ) < 1 / ((r : ℚ) - 1) := one_div_pos.mpr hr1_pos
      have hq_lt1 : 1 / ((r : ℚ) - 1) < 1 := by
        rw [div_lt_one hr1_pos]; exact hr1_gt1
      have hpow_lt : (1 / ((r : ℚ) - 1)) ^ (m - 1) < 1 / ((r : ℚ) - 1) := by
        calc (1 / ((r : ℚ) - 1)) ^ (m - 1)
            ≤ (1 / ((r : ℚ) - 1)) ^ 2 :=
              pow_le_pow_of_le_one (le_of_lt hq_pos) (le_of_lt hq_lt1) hm3
          _ < (1 / ((r : ℚ) - 1)) ^ 1 := by
              rw [sq, pow_one]; exact mul_lt_of_lt_one_right hq_pos hq_lt1
          _ = 1 / ((r : ℚ) - 1) := pow_one _
      have habs : -((-1 / ((r : ℚ) - 1)) ^ (m - 1)) ≤ (1 / ((r : ℚ) - 1)) ^ (m - 1) := by
        have heq : (-1 / ((r : ℚ) - 1)) ^ (m - 1) = (-1 : ℚ) ^ (m - 1) * (1 / ((r : ℚ) - 1)) ^ (m - 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [heq]
        rcases Nat.even_or_odd (m - 1) with hev | hodd
        · rw [hev.neg_one_pow, one_mul]
          have : 0 ≤ (1 / ((r : ℚ) - 1)) ^ (m - 1) := pow_nonneg (le_of_lt hq_pos) _
          linarith
        · rw [hodd.neg_one_pow]; linarith
      have htarget : 1 / ((r : ℚ) - 1) = (1 / (r : ℚ)) * (1 + 1 / ((r : ℚ) - 1)) := by
        field_simp [hrne, hr1ne]; ring
      rw [htarget]
      unfold bip340FPProb
      apply mul_lt_mul_of_pos_left _ (one_div_pos.mpr hr_pos)
      linarith
  have hle : ∀ m : ℕ, 1 ≤ m → bip340FPProb r m ≤ 1 / ((r : ℚ) - 1) := by
    intro m hm
    by_cases hm2 : m = 2
    · subst hm2; exact le_of_eq hp2
    · exact le_of_lt (hstrict m hm hm2)
  have hodd : ∀ m : ℕ, 1 ≤ m → Odd m → bip340FPProb r m < 1 / (r : ℚ) := by
    intro m hm hodd
    have hev : Even (m - 1) := by
      rcases hodd with ⟨t, rfl⟩
      exact ⟨t, by omega⟩
    unfold bip340FPProb
    have heq : (-1 / ((r : ℚ) - 1)) ^ (m - 1) = (1 / ((r : ℚ) - 1)) ^ (m - 1) := by
      rw [show (-1 / ((r : ℚ) - 1)) = -(1 / ((r : ℚ) - 1)) by ring, hev.neg_pow]
    rw [heq]
    have hpos : (0 : ℚ) < (1 / ((r : ℚ) - 1)) ^ (m - 1) := pow_pos (one_div_pos.mpr hr1_pos) _
    have : (1 / (r : ℚ)) * (1 - (1 / ((r : ℚ) - 1)) ^ (m - 1)) < (1 / (r : ℚ)) * 1 :=
      mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hr_pos)
    linarith
  have heven : ∀ m : ℕ, 2 ≤ m → Even m → 1 / (r : ℚ) < bip340FPProb r m := by
    intro m hm hev
    have hodd' : Odd (m - 1) := by
      rcases hev with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    unfold bip340FPProb
    have heq : (-1 / ((r : ℚ) - 1)) ^ (m - 1) = -((1 / ((r : ℚ) - 1)) ^ (m - 1)) := by
      rw [show (-1 / ((r : ℚ) - 1)) = -(1 / ((r : ℚ) - 1)) by ring, hodd'.neg_pow]
    rw [heq]
    have hpos : (0 : ℚ) < (1 / ((r : ℚ) - 1)) ^ (m - 1) := pow_pos (one_div_pos.mpr hr1_pos) _
    have : (1 / (r : ℚ)) * 1 < (1 / (r : ℚ)) * (1 - -((1 / ((r : ℚ) - 1)) ^ (m - 1))) :=
      mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr hr_pos)
    linarith
  refine ⟨hp1, hp2, hp3, hp3_lt, hle, hstrict, hodd, heven, ?_⟩
  intro k hk
  let δ : Fin k → ZMod r := fun i => if i.val = 1 then 1 else 0
  have h1ne0 : (1 : ZMod r) ≠ 0 := one_ne_zero
  have hδ0 : δ ⟨0, by omega⟩ = 0 := by simp [δ]
  have hfilt_eq : univ.filter (fun i : Fin k => δ i ≠ 0) = {⟨1, by omega⟩} := by
    ext i
    simp only [δ, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      split_ifs at h with hi
      · exact Fin.ext hi
      · exact False.elim (h rfl)
    · rintro rfl
      simp [h1ne0]
  have hcard1 : (univ.filter (fun i : Fin k => δ i ≠ 0)).card = 1 := by
    rw [hfilt_eq, card_singleton]
  refine ⟨δ, hδ0, hcard1, ?_, ?_⟩
  · have h2 := (bip340_batch_exact_fp_closed_form_proof.{0} (r := r) (k := k) hr2 (by omega) δ
      (by rw [hcard1])).2.1
    rw [hcard1, hp1] at h2
    exact h2
  · have hsum_raw : ∀ a : Fin (k - 1) → ZMod r,
        bip340BatchSumRaw (by omega) δ a = a ⟨0, by omega⟩ := by
      intro a
      unfold bip340BatchSumRaw
      rw [hδ0, zero_add]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [δ]
      · intro j _ hj
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [δ, hne]
      · intro h; exact False.elim (h (mem_univ _))
    have hraw_card :
        (univ.filter (fun a : Fin (k - 1) → ZMod r => bip340BatchSumRaw (by omega) δ a = 0)).card =
          r ^ (k - 2) := by
      have hcard_bij :
          (univ.filter (fun a : Fin (k - 1) → ZMod r => a ⟨0, by omega⟩ = 0)).card =
            (univ : Finset (Fin (k - 2) → ZMod r)).card := by
        refine Finset.card_bij
          (fun a _ => fun j : Fin (k - 2) => a ⟨j.val + 1, by omega⟩)
          (fun _ _ => mem_univ _) ?_ ?_
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [mem_filter, mem_univ, true_and] at ha₁ ha₂
          funext j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hj0, ha₁, ha₂]
          · have := congrFun heq ⟨j.val - 1, by omega⟩
            convert this using 2 <;> (ext; dsimp; omega)
        · intro b _
          refine ⟨fun j => if h : j.val = 0 then 0 else b ⟨j.val - 1, by omega⟩, ?_, ?_⟩
          · simp
          · funext j; simp
      have heq_f : univ.filter (fun a : Fin (k - 1) → ZMod r => bip340BatchSumRaw (by omega) δ a = 0) =
          univ.filter (fun a : Fin (k - 1) → ZMod r => a ⟨0, by omega⟩ = 0) := by
        ext a; simp [hsum_raw]
      rw [heq_f, hcard_bij, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hraw_card]
    push_cast
    have hexp : k - 1 = (k - 2) + 1 := by omega
    rw [hexp, pow_succ]
    have hpow_ne : (r : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ hrne
    field_simp [hrne, hpow_ne]

end SchnorrMuSig2FROST
