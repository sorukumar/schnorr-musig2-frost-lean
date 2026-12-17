/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Theorem 2: Exact Closed-Form BIP-340 Batch False-Positive Probability

Proves `bip340_batch_exact_fp_closed_form_proof`: for any prime `r > 2`, batch size `k ≥ 1`,
and defect vector `δ : Fin k → ZMod r` with `m ≥ 1` nonzero entries, the exact false-positive
probability over uniform nonzero BIP-340 weights `(a₂, ..., aₖ) ∈ ((ZMod r)ˣ)^(k-1)` is
`(1 / r) * (1 - (-1 / (r - 1)) ^ (m - 1))`, independent of whether `δ 0 = 0` or `δ 0 ≠ 0`.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

private lemma card_units_zmod {r : ℕ} [Fact (Nat.Prime r)] :
    Fintype.card (ZMod r)ˣ = r - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]

private def unitSumCard (r n : ℕ) [Fact (Nat.Prime r)] (c : ZMod r) : ℕ :=
  (univ.filter (fun u : Fin n → (ZMod r)ˣ => ∑ i : Fin n, (u i : ZMod r) = c)).card

private lemma unitSumCard_const_nonzero {r n : ℕ} [Fact (Nat.Prime r)]
    {c : ZMod r} (hc : c ≠ 0) :
    unitSumCard r n c = unitSumCard r n 1 := by
  unfold unitSumCard
  let cu : (ZMod r)ˣ := Units.mk0 c hc
  refine Finset.card_bij (fun u _ => fun i => cu⁻¹ * u i) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    calc ∑ i : Fin n, ((cu⁻¹ * u i : (ZMod r)ˣ) : ZMod r)
        = ∑ i : Fin n, ((cu⁻¹ : (ZMod r)ˣ) : ZMod r) * (u i : ZMod r) :=
          Finset.sum_congr rfl fun i _ => Units.val_mul cu⁻¹ (u i)
      _ = ((cu⁻¹ : (ZMod r)ˣ) : ZMod r) * ∑ i : Fin n, (u i : ZMod r) := by rw [← Finset.mul_sum]
      _ = ((cu⁻¹ : (ZMod r)ˣ) : ZMod r) * (cu : ZMod r) := by rw [hu]; rfl
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · intro u₁ _ u₂ _ h
    funext i
    have hi := congrFun h i
    exact mul_left_cancel hi
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    refine ⟨fun i => cu * v i, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      calc ∑ i : Fin n, ((cu * v i : (ZMod r)ˣ) : ZMod r)
          = ∑ i : Fin n, (cu : ZMod r) * (v i : ZMod r) :=
            Finset.sum_congr rfl fun i _ => Units.val_mul cu (v i)
        _ = (cu : ZMod r) * ∑ i : Fin n, (v i : ZMod r) := by rw [← Finset.mul_sum]
        _ = (cu : ZMod r) * 1 := by rw [hv]
        _ = c := by simp [cu]
    · funext i
      simp [inv_mul_cancel_left]

private lemma unitSumCard_zero_succ {r n : ℕ} [Fact (Nat.Prime r)] :
    unitSumCard r (n + 1) 0 = (r - 1) * unitSumCard r n 1 := by
  unfold unitSumCard
  let S := univ.filter (fun u : Fin (n + 1) → (ZMod r)ˣ => ∑ i : Fin (n + 1), (u i : ZMod r) = 0)
  have hpart : S.card = ∑ x : (ZMod r)ˣ, (S.filter (fun u => u (Fin.last n) = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u => u (Fin.last n)) (t := univ) (fun _ _ => mem_univ _)]
  rw [hpart]
  have hfiber : ∀ x : (ZMod r)ˣ,
      (S.filter (fun u => u (Fin.last n) = x)).card =
        (univ.filter (fun v : Fin n → (ZMod r)ˣ => ∑ i : Fin n, (v i : ZMod r) = -(x : ZMod r))).card := by
    intro x
    refine Finset.card_bij (fun u _ => Fin.init u) ?_ ?_ ?_
    · intro u hu
      simp only [S, mem_filter, mem_univ, true_and] at hu ⊢
      rcases hu with ⟨hsum, hlast⟩
      rw [Fin.sum_univ_castSucc] at hsum
      have hsum' : (∑ i : Fin n, (Fin.init u i : ZMod r)) + (x : ZMod r) = 0 := by
        simpa [Fin.init, hlast] using hsum
      exact eq_neg_of_add_eq_zero_left hsum'
    · intro u₁ hu₁ u₂ hu₂ hinit
      simp only [S, mem_filter, mem_univ, true_and] at hu₁ hu₂
      funext i
      refine Fin.lastCases ?_ ?_ i
      · rw [hu₁.2, hu₂.2]
      · intro j
        have := congrFun hinit j
        simpa [Fin.init] using this
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine ⟨Fin.snoc v x, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and, Fin.snoc_last, and_true]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hv, neg_add_cancel]
      · funext i; simp [Fin.init, Fin.snoc]
  calc ∑ x : (ZMod r)ˣ, (S.filter (fun u => u (Fin.last n) = x)).card
      = ∑ x : (ZMod r)ˣ, unitSumCard r n (-(x : ZMod r)) := by
        refine Finset.sum_congr rfl fun x _ => hfiber x
    _ = ∑ _x : (ZMod r)ˣ, unitSumCard r n 1 := by
        refine Finset.sum_congr rfl fun x _ =>
          unitSumCard_const_nonzero (neg_ne_zero.mpr x.ne_zero)
    _ = Fintype.card (ZMod r)ˣ * unitSumCard r n 1 := by simp
    _ = (r - 1) * unitSumCard r n 1 := by rw [card_units_zmod]

private lemma unitSumCard_total {r n : ℕ} [Fact (Nat.Prime r)] :
    unitSumCard r n 0 + (r - 1) * unitSumCard r n 1 = (r - 1) ^ n := by
  have htot : (univ : Finset (Fin n → (ZMod r)ˣ)).card = (r - 1) ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, card_units_zmod, Fintype.card_fin]
  have hpart : (univ : Finset (Fin n → (ZMod r)ˣ)).card =
      ∑ c : ZMod r, unitSumCard r n c := by
    unfold unitSumCard
    rw [Finset.card_eq_sum_card_fiberwise (f := fun u : Fin n → (ZMod r)ˣ => ∑ i : Fin n, (u i : ZMod r))
      (t := univ) (fun _ _ => mem_univ _)]
  rw [htot] at hpart
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod r))] at hpart
  have herase : ∑ c ∈ univ.erase (0 : ZMod r), unitSumCard r n c = (r - 1) * unitSumCard r n 1 := by
    calc ∑ c ∈ univ.erase (0 : ZMod r), unitSumCard r n c
        = ∑ _c ∈ univ.erase (0 : ZMod r), unitSumCard r n 1 := by
          refine Finset.sum_congr rfl fun c hc => unitSumCard_const_nonzero (mem_erase.mp hc).1
      _ = (univ.erase (0 : ZMod r)).card * unitSumCard r n 1 := by simp
      _ = (r - 1) * unitSumCard r n 1 := by
          rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  rw [herase] at hpart
  exact hpart.symm

private lemma unitSumCard_zero_closed_form {r : ℕ} [Fact (Nat.Prime r)] (n : ℕ) :
    (r : ℤ) * (unitSumCard r n 0 : ℤ) = ((r : ℤ) - 1) ^ n + ((r : ℤ) - 1) * (-1 : ℤ) ^ n := by
  have hr1 : 1 ≤ r := (Fact.out : Nat.Prime r).one_le
  have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  induction n with
  | zero =>
    have h0 : unitSumCard r 0 0 = 1 := by
      unfold unitSumCard
      have : univ.filter (fun u : Fin 0 → (ZMod r)ˣ => ∑ i : Fin 0, (u i : ZMod r) = 0) = univ := by
        ext u; simp
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [h0]
    ring
  | succ n ih =>
    have hrec : unitSumCard r (n + 1) 0 + unitSumCard r n 0 = (r - 1) ^ n := by
      rw [unitSumCard_zero_succ, add_comm]
      exact unitSumCard_total
    have hrecZ : (unitSumCard r (n + 1) 0 : ℤ) + (unitSumCard r n 0 : ℤ) = ((r : ℤ) - 1) ^ n := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hrec
      push_cast at this
      rwa [hsub] at this
    calc (r : ℤ) * (unitSumCard r (n + 1) 0 : ℤ)
        = (r : ℤ) * (((r : ℤ) - 1) ^ n - (unitSumCard r n 0 : ℤ)) := by
          congr 1; linarith
      _ = (r : ℤ) * ((r : ℤ) - 1) ^ n - (r : ℤ) * (unitSumCard r n 0 : ℤ) := by ring
      _ = (r : ℤ) * ((r : ℤ) - 1) ^ n - (((r : ℤ) - 1) ^ n + ((r : ℤ) - 1) * (-1 : ℤ) ^ n) := by rw [ih]
      _ = ((r : ℤ) - 1) ^ (n + 1) + ((r : ℤ) - 1) * (-1 : ℤ) ^ (n + 1) := by ring

private lemma unitSumCard_one_closed_form {r : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (n : ℕ) :
    (r : ℤ) * (unitSumCard r n 1 : ℤ) = ((r : ℤ) - 1) ^ n - (-1 : ℤ) ^ n := by
  have hsucc := unitSumCard_zero_closed_form (r := r) (n + 1)
  rw [unitSumCard_zero_succ] at hsucc
  have hsub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  push_cast at hsucc
  rw [hsub] at hsucc
  have hmul : ((r : ℤ) - 1) * ((r : ℤ) * (unitSumCard r n 1 : ℤ)) =
      ((r : ℤ) - 1) * (((r : ℤ) - 1) ^ n - (-1 : ℤ) ^ n) := by
    calc ((r : ℤ) - 1) * ((r : ℤ) * (unitSumCard r n 1 : ℤ))
        = (r : ℤ) * (((r : ℤ) - 1) * (unitSumCard r n 1 : ℤ)) := by ring
      _ = ((r : ℤ) - 1) ^ (n + 1) + ((r : ℤ) - 1) * (-1 : ℤ) ^ (n + 1) := hsucc
      _ = ((r : ℤ) - 1) * (((r : ℤ) - 1) ^ n - (-1 : ℤ) ^ n) := by ring
  have hne : ((r : ℤ) - 1) ≠ 0 := by omega
  exact mul_left_cancel₀ hne hmul

private lemma weighted_unit_sum_card {r n : ℕ} [Fact (Nat.Prime r)]
    (w : Fin n → ZMod r) (c : ZMod r) :
    let J := univ.filter (fun j : Fin n => w j ≠ 0)
    (univ.filter (fun a : Fin n → (ZMod r)ˣ => ∑ j : Fin n, (a j : ZMod r) * w j = c)).card =
      (r - 1) ^ (n - J.card) * unitSumCard r J.card c := by
  intro J
  have hsum_eq : ∀ a : Fin n → (ZMod r)ˣ,
      (∑ j : Fin n, (a j : ZMod r) * w j) = ∑ j ∈ J, (a j : ZMod r) * w j := by
    intro a
    symm
    refine Finset.sum_subset (subset_univ J) fun j _ hj => ?_
    have hw0 : w j = 0 := by
      by_contra hne
      exact hj (mem_filter.mpr ⟨mem_univ j, hne⟩)
    simp [hw0]
  let eJ : J ≃ Fin J.card := J.equivFin
  let S_lhs := univ.filter (fun a : Fin n → (ZMod r)ˣ => ∑ j : Fin n, (a j : ZMod r) * w j = c)
  let S_rhs := (univ : Finset ({j : Fin n // j ∉ J} → (ZMod r)ˣ)) ×ˢ
      (univ.filter (fun u : Fin J.card → (ZMod r)ˣ => ∑ i : Fin J.card, (u i : ZMod r) = c))
  have hbij : S_lhs.card = S_rhs.card := by
    refine Finset.card_bij
      (fun a _ => (fun j : {j : Fin n // j ∉ J} => a j.1,
        fun i : Fin J.card =>
          let j := eJ.symm i
          a j.1 * Units.mk0 (w j.1) (mem_filter.mp j.2).2)) ?_ ?_ ?_
    · intro a ha
      simp only [S_lhs, mem_filter, mem_univ, true_and] at ha
      simp only [S_rhs, mem_product, mem_univ, true_and, mem_filter]
      rw [← ha, hsum_eq a]
      rw [← Finset.sum_attach (s := J)]
      refine Finset.sum_equiv eJ.symm (fun _ => by simp) fun i _ => ?_
      simp [Units.val_mul]
    · intro a₁ _ a₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext j
      by_cases hj : j ∈ J
      · have hi := congrFun h2 (eJ ⟨j, hj⟩)
        simp only [Equiv.symm_apply_apply] at hi
        exact mul_right_cancel hi
      · exact congrFun h1 ⟨j, hj⟩
    · intro p hp
      simp only [S_rhs, mem_product, mem_univ, true_and, mem_filter] at hp
      let a : Fin n → (ZMod r)ˣ := fun j =>
        if hj : j ∈ J then
          p.2 (eJ ⟨j, hj⟩) * (Units.mk0 (w j) (mem_filter.mp hj).2)⁻¹
        else
          p.1 ⟨j, hj⟩
      refine ⟨a, ?_, ?_⟩
      · simp only [S_lhs, mem_filter, mem_univ, true_and]
        rw [hsum_eq a, ← Finset.sum_attach (s := J)]
        rw [← hp]
        refine Finset.sum_equiv eJ (fun _ => by simp) fun j _ => ?_
        have hj : j.1 ∈ J := j.2
        have hwne : w j.1 ≠ 0 := (mem_filter.mp hj).2
        simp [a, hj, mul_assoc, inv_mul_cancel₀ hwne]
      · refine Prod.ext ?_ ?_
        · funext j
          simp [a, j.2]
        · funext i
          have hj : (eJ.symm i).1 ∈ J := (eJ.symm i).2
          simp [a, hj, mul_assoc]
  rw [hbij]
  simp only [S_rhs, Finset.card_product, Finset.card_univ, Fintype.card_fun, card_units_zmod]
  have hcomp : Fintype.card {j : Fin n // j ∉ J} = n - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcardJ : Fintype.card {j : Fin n // j ∈ J} = J.card := Fintype.card_coe J
    rw [hcardJ]
  rw [hcomp]
  rfl

theorem bip340_batch_exact_fp_closed_form_proof
    {r k : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (hk : 1 ≤ k)
    (δ : Fin k → ZMod r) (hm : 1 ≤ (univ.filter (fun i : Fin k => δ i ≠ 0)).card) :
    let m := (univ.filter (fun i : Fin k => δ i ≠ 0)).card
    Fintype.card (Fin (k - 1) → (ZMod r)ˣ) = (r - 1) ^ (k - 1) ∧
    (((univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ => bip340BatchSum hk δ a = 0)).card : ℚ) /
      (((r : ℚ) - 1) ^ (k - 1)) = bip340FPProb r m) ∧
    (∀ {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G), G₀ ≠ 0 →
      ∀ a : Fin (k - 1) → (ZMod r)ˣ,
        (δ ⟨0, hk⟩ • G₀ + ∑ j : Fin (k - 1), (a j : ZMod r) • (δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ • G₀) = 0) ↔
          bip340BatchSum hk δ a = 0) := by
  intro m
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_fun, card_units_zmod, Fintype.card_fin]
  · let w : Fin (k - 1) → ZMod r := fun j => δ ⟨j.val + 1, by omega⟩
    let J := univ.filter (fun j : Fin (k - 1) => w j ≠ 0)
    have hfilt :
        (univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ => bip340BatchSum hk δ a = 0)) =
        (univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ => ∑ j : Fin (k - 1), (a j : ZMod r) * w j = -δ ⟨0, hk⟩)) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [mem_univ, true_and, bip340BatchSum, w]
      constructor
      · intro h; exact eq_neg_of_add_eq_zero_right h
      · intro h; rw [h, add_neg_cancel]
    rw [hfilt]
    have hcard := weighted_unit_sum_card w (-δ ⟨0, hk⟩)
    dsimp only at hcard
    -- Relate m and J.card
    have hm_rel : m = (if δ ⟨0, hk⟩ ≠ 0 then 1 else 0) + J.card := by
      have hcard_split :
          (univ.filter (fun i : Fin k => δ i ≠ 0)).card =
          ((univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i = ⟨0, hk⟩)).card +
          ((univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i ≠ ⟨0, hk⟩)).card := by
        simpa only [ne_eq] using
          (Finset.card_filter_add_card_filter_not (s := univ.filter (fun i : Fin k => δ i ≠ 0))
            (p := fun i => i = ⟨0, hk⟩)).symm
      have h0card : ((univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i = ⟨0, hk⟩)).card =
          if δ ⟨0, hk⟩ ≠ 0 then 1 else 0 := by
        split_ifs with h0
        · have : (univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i = ⟨0, hk⟩) = {⟨0, hk⟩} := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨h0, rfl⟩
          rw [this, card_singleton]
        · have : (univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i = ⟨0, hk⟩) = ∅ := by
            ext i; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_and]
            intro hne heq; subst heq; exact h0 hne
          rw [this, card_empty]
      have htail : ((univ.filter (fun i : Fin k => δ i ≠ 0)).filter (fun i => i ≠ ⟨0, hk⟩)).card = J.card := by
        refine Finset.card_bij
          (fun i hi => ⟨i.val - 1, by
            have hne : i ≠ ⟨0, hk⟩ := (mem_filter.mp hi).2
            have hv : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
            omega⟩) ?_ ?_ ?_
        · intro i hi
          have hne : i ≠ ⟨0, hk⟩ := (mem_filter.mp hi).2
          have hv : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
          have hδ : δ i ≠ 0 := (mem_filter.mp (mem_filter.mp hi).1).2
          simp only [J, w, mem_filter, mem_univ, true_and]
          convert hδ using 2
          ext; dsimp; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          have hv1 : i₁.val ≠ 0 := fun hz => (mem_filter.mp hi₁).2 (Fin.ext hz)
          have hv2 : i₂.val ≠ 0 := fun hz => (mem_filter.mp hi₂).2 (Fin.ext hz)
          have hval := congrArg Fin.val heq
          dsimp at hval
          exact Fin.ext (by omega)
        · intro j hj
          simp only [J, w, mem_filter, mem_univ, true_and] at hj
          refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            refine ⟨hj, fun heq => ?_⟩
            have := congrArg Fin.val heq
            dsimp at this; omega
          · ext; dsimp
      dsimp only [m]
      rw [hcard_split, h0card, htail]
    have hm_le : m ≤ k := by
      calc m ≤ (univ : Finset (Fin k)).card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    have hcount : (univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ =>
          ∑ j : Fin (k - 1), (a j : ZMod r) * w j = -δ ⟨0, hk⟩)).card =
        (r - 1) ^ (k - m) * unitSumCard r (m - 1) 1 := by
      rw [hcard]
      by_cases h0 : δ ⟨0, hk⟩ = 0
      · have hJcard : J.card = m := by
          simpa [h0] using hm_rel.symm
        have hJle : J.card ≤ k - 1 := by
          calc J.card ≤ (univ : Finset (Fin (k - 1))).card := Finset.card_le_univ _
            _ = k - 1 := Fintype.card_fin (k - 1)
        have hmlt : m ≤ k - 1 := hJcard ▸ hJle
        rw [h0, neg_zero, hJcard]
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rhs; rw [hm_eq]
        rw [unitSumCard_zero_succ]
        rw [← mul_assoc, ← pow_succ]
        rw [show k - 1 - m + 1 = k - m by omega]
      · have hJcard : J.card = m - 1 := by
          have : m = 1 + J.card := by simpa [h0] using hm_rel
          omega
        rw [hJcard, unitSumCard_const_nonzero (neg_ne_zero.mpr h0)]
        have hexp : k - 1 - (m - 1) = k - m := by omega
        rw [hexp]
    rw [hcount]
    have huQ : ((unitSumCard r (m - 1) 1 : ℚ)) =
        (((r : ℚ) - 1) ^ (m - 1) - (-1 : ℚ) ^ (m - 1)) / (r : ℚ) := by
      have huZ := unitSumCard_one_closed_form (r := r) hr2 (m - 1)
      have huQ' : (r : ℚ) * (unitSumCard r (m - 1) 1 : ℚ) =
          ((r : ℚ) - 1) ^ (m - 1) - (-1 : ℚ) ^ (m - 1) := by
        exact_mod_cast huZ
      have hrne : (r : ℚ) ≠ 0 := by positivity
      field_simp [hrne]
      linarith
    have hsubQ : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hrne : (r : ℚ) ≠ 0 := by positivity
    have hr1ne : ((r : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) < (r : ℚ) := by exact_mod_cast hr2
      linarith
    push_cast
    rw [hsubQ, huQ]
    unfold bip340FPProb
    have hpow : ((r : ℚ) - 1) ^ (k - m) * ((r : ℚ) - 1) ^ (m - 1) = ((r : ℚ) - 1) ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_ne : ((r : ℚ) - 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ hr1ne
    have hpowm_ne : ((r : ℚ) - 1) ^ (m - 1) ≠ 0 := pow_ne_zero _ hr1ne
    rw [div_pow]
    field_simp [hrne, hr1ne, hpow_ne, hpowm_ne]
    rw [hpow]
    ring
  · intro G _ _ G₀ hG₀ a
    have hrewrite :
        δ ⟨0, hk⟩ • G₀ + ∑ j : Fin (k - 1), (a j : ZMod r) • (δ ⟨j.val + 1, by omega⟩ • G₀) =
        (bip340BatchSum hk δ a) • G₀ := by
      unfold bip340BatchSum
      rw [add_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul]
    rw [hrewrite, smul_eq_zero, or_iff_left hG₀]

end SchnorrMuSig2FROST
