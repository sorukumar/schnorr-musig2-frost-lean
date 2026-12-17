/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic

/-!
# Theorem 4: Tight Separation Between Independent Short Randomizers and Vandermonde Power Batching

Proves `short_randomizer_vs_vandermonde_tight_separation_proof`: for any prime `r > 2`,
batch size `k ≥ 1`, and nonempty subset `S ⊆ (ZMod r)ˣ` of size `M = |S|`:
- Independent short randomizers `a ∈ S^(k-1)` achieve false-positive probability `≤ 1/M`
  (independent of `k`), `0` for `m = 1`, and exact attainment `1/M` at `m = 2` (for `k ≥ 2`).
- Vandermonde powers `(1, a, ..., a^(k-1))` with `a ∈ S` satisfy `≤ (k - 1)/M` (via Mathlib
  `MvPolynomial.schwartz_zippel_totalDegree`), with an explicit splitting-polynomial witness
  attaining exact equality `(k - 1)/M` whenever `k - 1 ≤ M`.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

theorem short_randomizer_vs_vandermonde_tight_separation_proof
    {r k : ℕ} [Fact (Nat.Prime r)] (_hr2 : 2 < r) (hk : 1 ≤ k)
    (S : Finset (ZMod r)) (hS_nz : ∀ s ∈ S, s ≠ 0) (hS_ne : S.Nonempty) :
    (∀ δ : Fin k → ZMod r, (∃ i, δ i ≠ 0) →
      (((Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
          (fun a => bip340BatchSumRaw hk δ a = 0)).card : ℚ) / ((S.card : ℚ) ^ (k - 1)) ≤ 1 / (S.card : ℚ)) ∧
    (∀ δ : Fin k → ZMod r, (univ.filter (fun i : Fin k => δ i ≠ 0)).card = 1 →
      (((Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
          (fun a => bip340BatchSumRaw hk δ a = 0)).card : ℚ) / ((S.card : ℚ) ^ (k - 1)) = 0) ∧
    (2 ≤ k → ∃ δ : Fin k → ZMod r, (univ.filter (fun i : Fin k => δ i ≠ 0)).card = 2 ∧
      (((Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
          (fun a => bip340BatchSumRaw hk δ a = 0)).card : ℚ) / ((S.card : ℚ) ^ (k - 1)) = 1 / (S.card : ℚ)) ∧
    (∀ δ : Fin k → ZMod r, (∃ i, δ i ≠ 0) →
      ((S.filter (fun a => vandermondeSum δ a = 0)).card : ℚ) / (S.card : ℚ) ≤ ((k - 1 : ℕ) : ℚ) / (S.card : ℚ)) ∧
    (k - 1 ≤ S.card → ∃ δ : Fin k → ZMod r, (∃ i, δ i ≠ 0) ∧
      ((S.filter (fun a => vandermondeSum δ a = 0)).card : ℚ) / (S.card : ℚ) = ((k - 1 : ℕ) : ℚ) / (S.card : ℚ)) := by
  have hM_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hM_ne : (S.card : ℚ) ≠ 0 := ne_of_gt hM_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Independent short randomizers ≤ 1 / M
    intro δ ⟨i₀, hi₀⟩
    by_cases htail : ∃ j₀ : Fin (k - 1), δ ⟨j₀.val + 1, by omega⟩ ≠ 0
    · rcases htail with ⟨j₀, hj₀⟩
      have hk2 : 2 ≤ k := by have := j₀.isLt; omega
      let Fset := (Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
        (fun a => bip340BatchSumRaw hk δ a = 0)
      let cod := Fintype.piFinset (fun _ : {j : Fin (k - 1) // j ≠ j₀} => S)
      have hcard_le : Fset.card ≤ cod.card := by
        refine Finset.card_le_card_of_injOn (fun a => fun j : {j : Fin (k - 1) // j ≠ j₀} => a j.1) ?_ ?_
        · intro a ha
          simp only [Fset, Finset.mem_coe, mem_filter, Fintype.mem_piFinset] at ha
          simp only [cod, Finset.mem_coe, Fintype.mem_piFinset]
          exact fun j => ha.1 j.1
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Fset, Finset.mem_coe, mem_filter, Fintype.mem_piFinset] at ha₁ ha₂
          funext j
          by_cases hj : j = j₀
          · rw [hj]
            have h1 := ha₁.2
            have h2 := ha₂.2
            unfold bip340BatchSumRaw at h1 h2
            rw [← Finset.add_sum_erase _ _ (mem_univ j₀)] at h1 h2
            have hrest :
                (∑ x ∈ univ.erase j₀, a₁ x * δ ⟨x.val + 1, by omega⟩) =
                (∑ x ∈ univ.erase j₀, a₂ x * δ ⟨x.val + 1, by omega⟩) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hne : x ≠ j₀ := (mem_erase.mp hx).1
              have hax : a₁ x = a₂ x := congrFun heq ⟨x, hne⟩
              rw [hax]
            rw [hrest] at h1
            have hmul : a₁ j₀ * δ ⟨j₀.val + 1, by omega⟩ = a₂ j₀ * δ ⟨j₀.val + 1, by omega⟩ := by
              linear_combination h1 - h2
            exact mul_right_cancel₀ hj₀ hmul
          · exact (congrFun heq ⟨j, hj⟩ : a₁ j = a₂ j)
      have hcod_card : cod.card = S.card ^ (k - 2) := by
        simp only [cod, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin]
        rfl
      rw [hcod_card] at hcard_le
      have hleQ : (Fset.card : ℚ) ≤ (S.card : ℚ) ^ (k - 2) := by exact_mod_cast hcard_le
      have hexp : k - 1 = (k - 2) + 1 := by omega
      calc (Fset.card : ℚ) / (S.card : ℚ) ^ (k - 1)
          ≤ (S.card : ℚ) ^ (k - 2) / (S.card : ℚ) ^ (k - 1) :=
            div_le_div_of_nonneg_right hleQ (pow_nonneg (le_of_lt hM_pos) _)
        _ = 1 / (S.card : ℚ) := by
            rw [hexp, pow_succ]
            have hpow_ne : (S.card : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ hM_ne
            field_simp [hM_ne, hpow_ne]
    · push Not at htail
      have hδ0 : δ ⟨0, hk⟩ ≠ 0 := by
        by_cases hi0 : i₀.val = 0
        · have : i₀ = ⟨0, hk⟩ := Fin.ext hi0
          rwa [← this]
        · exfalso
          have h := htail ⟨i₀.val - 1, by omega⟩
          apply hi₀
          convert h using 2
          ext; dsimp; omega
      have hempty : (Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
          (fun a => bip340BatchSumRaw hk δ a = 0) = ∅ := by
        ext a
        simp only [mem_filter, Fintype.mem_piFinset, notMem_empty, iff_false, not_and]
        intro _
        unfold bip340BatchSumRaw
        have hsz : ∑ j : Fin (k - 1), a j * δ ⟨j.val + 1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [htail j, mul_zero]
        rw [hsz, add_zero]
        exact hδ0
      rw [hempty, card_empty, Nat.cast_zero, zero_div]
      exact le_of_lt (one_div_pos.mpr hM_pos)
  · -- Part 2: m = 1 ⇒ probability = 0
    intro δ hm1
    have hfilt_ne : (univ.filter (fun i : Fin k => δ i ≠ 0)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases Finset.card_eq_one.mp hm1 with ⟨i₀, hi₀_eq⟩
    have hi₀_nz : δ i₀ ≠ 0 := by
      have : i₀ ∈ univ.filter (fun i : Fin k => δ i ≠ 0) := by rw [hi₀_eq]; exact mem_singleton_self i₀
      exact (mem_filter.mp this).2
    have hother_zero : ∀ i : Fin k, i ≠ i₀ → δ i = 0 := by
      intro i hne
      by_contra hnz
      have : i ∈ univ.filter (fun i : Fin k => δ i ≠ 0) := mem_filter.mpr ⟨mem_univ i, hnz⟩
      rw [hi₀_eq, mem_singleton] at this
      exact hne this
    have hempty : (Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
        (fun a => bip340BatchSumRaw hk δ a = 0) = ∅ := by
      ext a
      simp only [mem_filter, Fintype.mem_piFinset, notMem_empty, iff_false, not_and]
      intro ha
      unfold bip340BatchSumRaw
      by_cases hi0 : i₀ = ⟨0, hk⟩
      · have hsz : ∑ j : Fin (k - 1), a j * δ ⟨j.val + 1, by omega⟩ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (⟨j.val + 1, by omega⟩ : Fin k) ≠ i₀ := by
            rw [hi0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [hother_zero _ hne, mul_zero]
        rw [hsz, add_zero, ← hi0]
        exact hi₀_nz
      · have hδ0 : δ ⟨0, hk⟩ = 0 := hother_zero ⟨0, hk⟩ (Ne.symm hi0)
        have hival : i₀.val ≠ 0 := fun h => hi0 (Fin.ext h)
        let j₀ : Fin (k - 1) := ⟨i₀.val - 1, by omega⟩
        have hj0_eq : (⟨j₀.val + 1, by omega⟩ : Fin k) = i₀ := by ext; dsimp [j₀]; omega
        rw [hδ0, zero_add]
        rw [Finset.sum_eq_single j₀]
        · rw [hj0_eq]
          exact mul_ne_zero (hS_nz (a j₀) (ha j₀)) hi₀_nz
        · intro j _ hne
          have hne' : (⟨j.val + 1, by omega⟩ : Fin k) ≠ i₀ := by
            intro heq; apply hne; ext; have := congrArg Fin.val heq; dsimp [j₀] at this ⊢; omega
          rw [hother_zero _ hne', mul_zero]
        · intro h; exact False.elim (h (mem_univ _))
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
  · -- Part 3: 2 ≤ k ⇒ exact attainment 1 / M at m = 2
    intro hk2
    rcases hS_ne with ⟨s₀, hs₀⟩
    have hs₀_nz : s₀ ≠ 0 := hS_nz s₀ hs₀
    let δ : Fin k → ZMod r := fun i => if i.val = 0 then -s₀ else if i.val = 1 then 1 else 0
    have hfilt_eq : univ.filter (fun i : Fin k => δ i ≠ 0) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [δ, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        by_cases h0 : i.val = 0
        · left; exact Fin.ext h0
        · by_cases h1 : i.val = 1
          · right; exact Fin.ext h1
          · simp [h0, h1] at h
      · rintro (rfl | rfl)
        · simp [neg_ne_zero.mpr hs₀_nz]
        · simp
    have hcard2 : (univ.filter (fun i : Fin k => δ i ≠ 0)).card = 2 := by
      rw [hfilt_eq, card_pair]
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    refine ⟨δ, hcard2, ?_⟩
    have hsum_eq : ∀ a : Fin (k - 1) → ZMod r,
        bip340BatchSumRaw hk δ a = -s₀ + a ⟨0, by omega⟩ := by
      intro a
      unfold bip340BatchSumRaw
      have hδ0 : δ ⟨0, hk⟩ = -s₀ := by simp [δ]
      rw [hδ0]
      congr 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [δ]
      · intro j _ hj
        have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [δ, hne]
      · intro h; exact False.elim (h (mem_univ _))
    have hcard_eq :
        ((Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
          (fun a => bip340BatchSumRaw hk δ a = 0)).card = S.card ^ (k - 2) := by
      have hbij :
          ((Fintype.piFinset (fun _ : Fin (k - 1) => S)).filter
            (fun a => bip340BatchSumRaw hk δ a = 0)).card =
          (Fintype.piFinset (fun _ : Fin (k - 2) => S)).card := by
        refine Finset.card_bij
          (fun a _ => fun j : Fin (k - 2) => a ⟨j.val + 1, by omega⟩) ?_ ?_ ?_
        · intro a ha
          simp only [mem_filter, Fintype.mem_piFinset] at ha ⊢
          exact fun j => ha.1 ⟨j.val + 1, by omega⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [mem_filter, Fintype.mem_piFinset, hsum_eq] at ha₁ ha₂
          have ha10 : a₁ ⟨0, by omega⟩ = s₀ := by linear_combination ha₁.2
          have ha20 : a₂ ⟨0, by omega⟩ = s₀ := by linear_combination ha₂.2
          funext j
          by_cases hj : j.val = 0
          · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [hj0, ha10, ha20]
          · have := congrFun heq ⟨j.val - 1, by omega⟩
            convert this using 2 <;> (ext; dsimp; omega)
        · intro b hb
          simp only [Fintype.mem_piFinset] at hb
          refine ⟨fun j => if h : j.val = 0 then s₀ else b ⟨j.val - 1, by omega⟩, ?_, ?_⟩
          · simp only [mem_filter, Fintype.mem_piFinset, hsum_eq]
            refine ⟨fun j => ?_, by simp⟩
            split_ifs with hj
            · exact hs₀
            · exact hb ⟨j.val - 1, by omega⟩
          · funext j; simp
      rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_eq]
    push_cast
    have hexp : k - 1 = (k - 2) + 1 := by omega
    rw [hexp, pow_succ]
    have hpow_ne : (S.card : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ hM_ne
    field_simp [hM_ne, hpow_ne]
  · -- Part 4: Vandermonde upper bound ≤ (k - 1) / M via Mathlib Schwartz-Zippel
    intro δ ⟨i₀, hi₀⟩
    let p : MvPolynomial (Fin 1) (ZMod r) :=
      ∑ i : Fin k, MvPolynomial.C (δ i) * (MvPolynomial.X 0) ^ i.val
    have hp_eval : ∀ a : ZMod r, MvPolynomial.eval (fun _ : Fin 1 => a) p = vandermondeSum δ a := by
      intro a
      simp only [p, vandermondeSum, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hp_ne : p ≠ 0 := by
      intro h0
      have hc : p.coeff (Finsupp.single (0 : Fin 1) i₀.val) = 0 := by rw [h0]; simp
      have hc' : p.coeff (Finsupp.single (0 : Fin 1) i₀.val) = δ i₀ := by
        simp only [p, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single i₀]
        · rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          simp
        · intro i _ hne
          rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.coeff_monomial]
          have hne' : Finsupp.single (0 : Fin 1) i.val ≠ Finsupp.single (0 : Fin 1) i₀.val := by
            intro heq
            apply hne
            have hval : i.val = i₀.val := by
              have := Finsupp.ext_iff.mp heq 0
              simpa using this
            exact Fin.ext hval
          simp [hne']
        · intro h; exact False.elim (h (mem_univ _))
      exact hi₀ (hc'.symm.trans hc)
    have hp_deg : p.totalDegree ≤ k - 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro i _
      calc (MvPolynomial.C (δ i) * (MvPolynomial.X (0 : Fin 1)) ^ i.val).totalDegree
          ≤ (MvPolynomial.C (δ i)).totalDegree + ((MvPolynomial.X (0 : Fin 1)) ^ i.val).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = i.val := by
            rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.totalDegree_monomial _ one_ne_zero]
            simp
        _ ≤ k - 1 := by have := i.isLt; omega
    have hsz := MvPolynomial.schwartz_zippel_totalDegree hp_ne S
    have hbij :
        (S.filter (fun a => vandermondeSum δ a = 0)).card =
        ((Fintype.piFinset (fun _ : Fin 1 => S)).filter (fun f => MvPolynomial.eval f p = 0)).card := by
      refine Finset.card_bij (fun a _ => fun _ : Fin 1 => a) ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, Fintype.mem_piFinset] at ha ⊢
        exact ⟨fun _ => ha.1, by rw [hp_eval]; exact ha.2⟩
      · intro a₁ _ a₂ _ h
        exact congrFun h 0
      · intro f hf
        simp only [mem_filter, Fintype.mem_piFinset] at hf
        refine ⟨f 0, ?_, ?_⟩
        · simp only [mem_filter]
          refine ⟨hf.1 0, ?_⟩
          rw [← hp_eval]
          have hfeq : (fun _ : Fin 1 => f 0) = f := by funext x; fin_cases x; rfl
          rw [hfeq]; exact hf.2
        · funext x; fin_cases x; rfl
    have hszQ :
        (((S.filter (fun a => vandermondeSum δ a = 0)).card : ℚ)) / (S.card : ℚ) ≤
          (p.totalDegree : ℚ) / (S.card : ℚ) := by
      rw [hbij]
      have hsz' :
          (((Fintype.piFinset (fun _ : Fin 1 => S)).filter (fun f => MvPolynomial.eval f p = 0)).card : ℚ≥0) /
            ((S.card : ℚ≥0) ^ 1) ≤ (p.totalDegree : ℚ≥0) / (S.card : ℚ≥0) := hsz
      rw [pow_one] at hsz'
      have hcast := NNRat.cast_le (K := ℚ).mpr hsz'
      simpa using hcast
    exact hszQ.trans (div_le_div_of_nonneg_right (by exact_mod_cast hp_deg) (le_of_lt hM_pos))
  · -- Part 5: Vandermonde exact attainment = (k - 1) / M via splitting polynomial
    intro hkle
    rcases Finset.exists_subset_card_eq hkle with ⟨T, hTS, hTcard⟩
    let P : Polynomial (ZMod r) := ∏ s ∈ T, (Polynomial.X - Polynomial.C s)
    have hP_monic : P.Monic := Polynomial.monic_prod_of_monic T _ fun s _ => Polynomial.monic_X_sub_C s
    have hP_deg : P.natDegree = k - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]
      simp [hTcard]
    let δ : Fin k → ZMod r := fun i => P.coeff i.val
    have hδ_ne : ∃ i : Fin k, δ i ≠ 0 := by
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      dsimp only [δ]
      rw [← hP_deg]
      change P.leadingCoeff ≠ 0
      rw [hP_monic.leadingCoeff]
      exact one_ne_zero
    have heval : ∀ a : ZMod r, vandermondeSum δ a = P.eval a := by
      intro a
      unfold vandermondeSum
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < k by omega)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hfilt_eq : S.filter (fun a => vandermondeSum δ a = 0) = T := by
      ext a
      simp only [mem_filter, heval, P, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro ⟨_, s, hs, rfl⟩; exact hs
      · intro ha; exact ⟨hTS ha, a, ha, rfl⟩
    refine ⟨δ, hδ_ne, ?_⟩
    rw [hfilt_eq, hTcard]

end SchnorrMuSig2FROST
