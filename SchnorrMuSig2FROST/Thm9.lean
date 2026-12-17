/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Tactic

/-!
# Theorem 9: Cross-Epoch Share-View Secrecy

Proves `frost_cross_epoch_perfect_hiding_proof`: under proactive resharing with thresholds `t, t' ≥ 1`
and compromised share sets `A, B ⊆ (ZMod r)ˣ` of sizes `|A| ≤ t - 1` and `|B| ≤ t' - 1`:
1. At the threshold boundary (`|A| = t - 1`, `|B| = t' - 1`), every candidate secret `x* ∈ ZMod r`
   has a unique consistent polynomial pair `(f, g)` matching `(f|_A, g|_B)`.
2. For all `|A| ≤ t - 1`, `|B| ≤ t' - 1`, every candidate secret `x*` has the same cross-epoch
   fiber cardinality `r ^ ((t - 1 - |A|) + (t' - 1 - |B|))`, so the aggregated share view
   `(f|_A, g|_B)` is statistically independent of `x` (posterior `1 / r` under uniform prior).
3. In the individual resharing sub-share view `(f|_A, (gᵢ|_B)_{i ∈ S})`, every candidate secret `x*`
   has the same fiber cardinality `r ^ ((t - 1 - |A|) + t * (t' - 1 - |B|))` and ratio `1 / r`.

Scope: this models secret-share material only. The group public key `Y = x • G₀` and any
Feldman/VSS commitments determine `x` information-theoretically (protecting it only computationally
under discrete logarithm), and are outside the modeled view, as are the full resharing polynomials
`g_a` held by corrupted old-epoch dealers `a ∈ A ∩ S`.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

private lemma polyOfCoeffs_eval {r t : ℕ} (c : Fin t → ZMod r) (x : ZMod r) :
    (polyOfCoeffs c).eval x = evalCoeffs c x := by
  simp [polyOfCoeffs, evalCoeffs, Polynomial.eval_finsetSum]

private lemma polyOfCoeffs_coeff {r t : ℕ} (c : Fin t → ZMod r) (n : ℕ) :
    (polyOfCoeffs c).coeff n = if h : n < t then c ⟨n, h⟩ else 0 := by
  unfold polyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro k _ hne
      have hval : n ≠ k.val := fun eq => hne (Fin.ext eq.symm)
      simp [hval]
    · intro hmem; exact False.elim (hmem (mem_univ _))
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hval : n ≠ k.val := by have := k.isLt; omega
    simp [hval]

private lemma eq_polyOfCoeffs_of_degree_lt {r t : ℕ} {p : Polynomial (ZMod r)}
    (hp : p.degree < (t : WithBot ℕ)) :
    polyOfCoeffs (fun k : Fin t => p.coeff k.val) = p := by
  ext n
  rw [polyOfCoeffs_coeff]
  split_ifs with h
  · rfl
  · symm
    exact Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt h)))

private lemma evalCoeffs_add {r t : ℕ} (c₁ c₂ : Fin t → ZMod r) (x : ZMod r) :
    evalCoeffs (c₁ + c₂) x = evalCoeffs c₁ x + evalCoeffs c₂ x := by
  unfold evalCoeffs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp [add_mul]

private lemma evalCoeffs_zero {r t : ℕ} (x : ZMod r) :
    evalCoeffs (0 : Fin t → ZMod r) x = 0 := by
  simp [evalCoeffs]

private lemma single_epoch_unique {r t : ℕ} [Fact (Nat.Prime r)]
    (A : Finset (ZMod r)) (hA0 : (0 : ZMod r) ∉ A) (hAcard : A.card = t - 1) (ht : 1 ≤ t)
    (vA : ZMod r → ZMod r) (x : ZMod r) :
    ∃! f : Polynomial (ZMod r),
      f.degree < (t : WithBot ℕ) ∧ f.eval 0 = x ∧ ∀ a ∈ A, f.eval a = vA a := by
  let T := insert (0 : ZMod r) A
  have hTcard : T.card = t := by
    rw [Finset.card_insert_of_notMem hA0, hAcard]
    omega
  let vals : ZMod r → ZMod r := fun z => if z = 0 then x else vA z
  let f₀ := Lagrange.interpolate T id vals
  refine ⟨f₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hdeg := Lagrange.degree_interpolate_lt vals (Set.injOn_id (T : Set (ZMod r)))
    rw [hTcard] at hdeg
    exact hdeg
  · have h0T : (0 : ZMod r) ∈ T := mem_insert_self 0 A
    have hev := Lagrange.eval_interpolate_at_node vals (Set.injOn_id (T : Set (ZMod r))) h0T
    exact hev.trans (by simp [vals])
  · intro a ha
    have haT : a ∈ T := mem_insert_of_mem ha
    have hane : a ≠ 0 := fun h => hA0 (h ▸ ha)
    have hev := Lagrange.eval_interpolate_at_node vals (Set.injOn_id (T : Set (ZMod r))) haT
    exact hev.trans (by simp [vals, hane])
  · intro f ⟨hfdeg, hf0, hfA⟩
    have hfdeg' : f.degree < (T.card : WithBot ℕ) := by simpa [hTcard] using hfdeg
    refine Lagrange.eq_interpolate_of_eval_eq vals (Set.injOn_id (T : Set (ZMod r))) hfdeg' ?_
    intro z hz
    rcases mem_insert.mp hz with rfl | hzA
    · simpa [vals] using hf0
    · have hzne : z ≠ 0 := fun h => hA0 (h ▸ hzA)
      simpa [vals, hzne] using hfA z hzA

private lemma single_epoch_fiber_card {r t : ℕ} [Fact (Nat.Prime r)] (ht : 1 ≤ t)
    (A : Finset (ZMod r)) (hA0 : (0 : ZMod r) ∉ A) (hAcard : A.card ≤ t - 1)
    (vA : ZMod r → ZMod r) (x : ZMod r) :
    (univ.filter (fun c : Fin t → ZMod r => c ⟨0, ht⟩ = x ∧ ∀ a ∈ A, evalCoeffs c a = vA a)).card =
      r ^ (t - 1 - A.card) := by
  let φ : (Fin t → ZMod r) →+ (ZMod r × (A → ZMod r)) :=
    { toFun := fun c => (c ⟨0, ht⟩, fun a => evalCoeffs c a.1)
      map_zero' := by
        refine Prod.ext rfl (funext fun a => evalCoeffs_zero a.1)
      map_add' := fun c₁ c₂ => by
        refine Prod.ext rfl (funext fun a => evalCoeffs_add c₁ c₂ a.1) }
  have hsurj : Function.Surjective φ := by
    intro ⟨y₀, yA⟩
    let T := insert (0 : ZMod r) A
    have hTcard : T.card = A.card + 1 := Finset.card_insert_of_notMem hA0
    let vals : ZMod r → ZMod r := fun z => if hz : z ∈ A then yA ⟨z, hz⟩ else y₀
    let p := Lagrange.interpolate T id vals
    have hTle : T.card ≤ t := by rw [hTcard]; omega
    have hpdeg : p.degree < (t : WithBot ℕ) := by
      calc p.degree < (T.card : WithBot ℕ) :=
            Lagrange.degree_interpolate_lt vals (Set.injOn_id (T : Set (ZMod r)))
        _ ≤ (t : WithBot ℕ) := WithBot.coe_le_coe.mpr hTle
    let c : Fin t → ZMod r := fun k => p.coeff k.val
    have hpc : polyOfCoeffs c = p := eq_polyOfCoeffs_of_degree_lt hpdeg
    refine ⟨c, ?_⟩
    refine Prod.ext ?_ (funext fun a => ?_)
    · change p.coeff 0 = y₀
      rw [Polynomial.coeff_zero_eq_eval_zero]
      have h0T : (0 : ZMod r) ∈ T := mem_insert_self 0 A
      have hev := Lagrange.eval_interpolate_at_node vals (Set.injOn_id (T : Set (ZMod r))) h0T
      exact hev.trans (by simp [vals, hA0])
    · change evalCoeffs c a.1 = yA a
      rw [← polyOfCoeffs_eval, hpc]
      have haT : a.1 ∈ T := mem_insert_of_mem a.2
      have hev := Lagrange.eval_interpolate_at_node vals (Set.injOn_id (T : Set (ZMod r))) haT
      exact hev.trans (by simp [vals, a.2])
  have hfiber_const : ∀ y : ZMod r × (A → ZMod r),
      (univ.filter (fun c : Fin t → ZMod r => φ c = y)).card =
      (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card := by
    intro y
    rcases hsurj y with ⟨c₀, hc₀⟩
    refine Finset.card_bij (fun c _ => c - c₀) ?_ ?_ ?_
    · intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [map_sub, hc, hc₀, sub_self]
    · intro c₁ _ c₂ _ h
      exact sub_left_inj.mp h
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      refine ⟨u + c₀, ?_, by abel⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [map_add, hu, hc₀, zero_add]
  have htot : (univ : Finset (Fin t → ZMod r)).card =
      ∑ y : ZMod r × (A → ZMod r), (univ.filter (fun c : Fin t → ZMod r => φ c = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun _ _ => mem_univ _)]
  have hker_eq : (r ^ (A.card + 1)) * (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card = r ^ t := by
    have hsum : ∑ y : ZMod r × (A → ZMod r), (univ.filter (fun c : Fin t → ZMod r => φ c = y)).card =
        Fintype.card (ZMod r × (A → ZMod r)) * (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card := by
      calc ∑ y : ZMod r × (A → ZMod r), (univ.filter (fun c : Fin t → ZMod r => φ c = y)).card
          = ∑ _y : ZMod r × (A → ZMod r), (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card :=
            Finset.sum_congr rfl fun y _ => hfiber_const y
        _ = Fintype.card (ZMod r × (A → ZMod r)) * (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card := by
            simp
    rw [hsum] at htot
    have hdom : (univ : Finset (Fin t → ZMod r)).card = r ^ t := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcod : Fintype.card (ZMod r × (A → ZMod r)) = r ^ (A.card + 1) := by
      rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, pow_succ, mul_comm]
    rw [hdom, hcod] at htot
    exact htot.symm
  have hker : (univ.filter (fun c : Fin t → ZMod r => φ c = 0)).card = r ^ (t - 1 - A.card) := by
    have hrpos : 0 < r ^ (A.card + 1) := pow_pos (Fact.out : Nat.Prime r).pos _
    have hpow : r ^ t = r ^ (A.card + 1) * r ^ (t - 1 - A.card) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hker_eq
    exact Nat.eq_of_mul_eq_mul_left hrpos hker_eq
  have heq_set :
      univ.filter (fun c : Fin t → ZMod r => c ⟨0, ht⟩ = x ∧ ∀ a ∈ A, evalCoeffs c a = vA a) =
      univ.filter (fun c : Fin t → ZMod r => φ c = (x, fun a => vA a.1)) := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    change (c ⟨0, ht⟩ = x ∧ ∀ a ∈ A, evalCoeffs c a = vA a) ↔
      (c ⟨0, ht⟩, fun a : A => evalCoeffs c a.1) = (x, fun a : A => vA a.1)
    rw [Prod.mk.injEq, funext_iff, Subtype.forall]
  rw [heq_set, hfiber_const, hker]

open Classical in
theorem frost_cross_epoch_perfect_hiding_proof
    {r t t' : ℕ} [Fact (Nat.Prime r)] (_hr2 : 2 < r) (ht : 1 ≤ t) (ht' : 1 ≤ t')
    (A B : Finset (ZMod r)) (hA0 : (0 : ZMod r) ∉ A) (hB0 : (0 : ZMod r) ∉ B)
    (hAcard : A.card ≤ t - 1) (hBcard : B.card ≤ t' - 1) (vA vB : ZMod r → ZMod r) :
    (A.card = t - 1 → B.card = t' - 1 → ∀ x : ZMod r,
      ∃! fg : Polynomial (ZMod r) × Polynomial (ZMod r),
        fg.1.degree < (t : WithBot ℕ) ∧ fg.2.degree < (t' : WithBot ℕ) ∧
        fg.1.eval 0 = x ∧ fg.2.eval 0 = x ∧
        (∀ a ∈ A, fg.1.eval a = vA a) ∧ (∀ b ∈ B, fg.2.eval b = vB b)) ∧
    (∀ (c : Fin t → ZMod r) (x : ZMod r), (polyOfCoeffs c).eval x = evalCoeffs c x) ∧
    (∀ x : ZMod r,
      (univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
        cc.1 ⟨0, ht⟩ = x ∧ cc.2 ⟨0, ht'⟩ = x ∧
        (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b))).card =
        r ^ ((t - 1 - A.card) + (t' - 1 - B.card))) ∧
    (let total := (univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
        cc.1 ⟨0, ht⟩ = cc.2 ⟨0, ht'⟩ ∧
        (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b))).card
     total = r ^ (1 + (t - 1 - A.card) + (t' - 1 - B.card)) ∧
     ∀ x : ZMod r,
       ((univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
         cc.1 ⟨0, ht⟩ = x ∧ cc.2 ⟨0, ht'⟩ = x ∧
         (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b))).card : ℚ) / (total : ℚ) = 1 / (r : ℚ)) ∧
    (∀ (S : Finset (ZMod r)), S.card = t → (0 : ZMod r) ∉ S → ∀ (w : ZMod r → ZMod r → ZMod r),
      let fullTotal := (univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
        (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
        (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
          ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))).card
      fullTotal = r ^ (1 + (t - 1 - A.card) + t * (t' - 1 - B.card)) ∧
      ∀ x : ZMod r,
        (univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
          cfg.1 ⟨0, ht⟩ = x ∧ (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
          (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
            ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))).card =
          r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) ∧
        (((univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
          cfg.1 ⟨0, ht⟩ = x ∧ (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
          (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
            ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))).card : ℚ) / (fullTotal : ℚ) = 1 / (r : ℚ))) := by
  have hrpos : 0 < r := (Fact.out : Nat.Prime r).pos
  have hrneQ : (r : ℚ) ≠ 0 := by positivity
  have hcross_fiber : ∀ x : ZMod r,
      (univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
        cc.1 ⟨0, ht⟩ = x ∧ cc.2 ⟨0, ht'⟩ = x ∧
        (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b))).card =
      r ^ ((t - 1 - A.card) + (t' - 1 - B.card)) := by
    intro x
    let FA := univ.filter (fun c : Fin t → ZMod r => c ⟨0, ht⟩ = x ∧ ∀ a ∈ A, evalCoeffs c a = vA a)
    let FB := univ.filter (fun c : Fin t' → ZMod r => c ⟨0, ht'⟩ = x ∧ ∀ b ∈ B, evalCoeffs c b = vB b)
    have hprod :
        univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
          cc.1 ⟨0, ht⟩ = x ∧ cc.2 ⟨0, ht'⟩ = x ∧
          (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b)) = FA ×ˢ FB := by
      ext ⟨c₁, c₂⟩
      simp only [FA, FB, mem_filter, mem_univ, true_and, mem_product]
      tauto
    rw [hprod, Finset.card_product,
      single_epoch_fiber_card ht A hA0 hAcard vA x,
      single_epoch_fiber_card ht' B hB0 hBcard vB x, pow_add]
  refine ⟨?_, polyOfCoeffs_eval, hcross_fiber, ?_, ?_⟩
  · -- Part 1: Unique (f, g) at threshold boundary
    intro hAeq hBeq x
    rcases single_epoch_unique A hA0 hAeq ht vA x with ⟨f₀, ⟨hf0_deg, hf0_0, hf0_A⟩, hf0_uniq⟩
    rcases single_epoch_unique B hB0 hBeq ht' vB x with ⟨g₀, ⟨hg0_deg, hg0_0, hg0_B⟩, hg0_uniq⟩
    refine ⟨(f₀, g₀), ⟨hf0_deg, hg0_deg, hf0_0, hg0_0, hf0_A, hg0_B⟩, ?_⟩
    rintro ⟨f, g⟩ ⟨hf_deg, hg_deg, hf_0, hg_0, hf_A, hg_B⟩
    exact Prod.ext (hf0_uniq f ⟨hf_deg, hf_0, hf_A⟩) (hg0_uniq g ⟨hg_deg, hg_0, hg_B⟩)
  · -- Part 4: Total and uniform posterior 1/r for aggregate cross-epoch model
    intro total
    let Tset := univ.filter (fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) =>
        cc.1 ⟨0, ht⟩ = cc.2 ⟨0, ht'⟩ ∧
        (∀ a ∈ A, evalCoeffs cc.1 a = vA a) ∧ (∀ b ∈ B, evalCoeffs cc.2 b = vB b))
    have htot_eq : total = r ^ (1 + (t - 1 - A.card) + (t' - 1 - B.card)) := by
      dsimp only [total]
      change Tset.card = _
      rw [Finset.card_eq_sum_card_fiberwise (f := fun cc : (Fin t → ZMod r) × (Fin t' → ZMod r) => cc.1 ⟨0, ht⟩)
        (t := univ) (fun _ _ => mem_univ _)]
      have hterm : ∀ x : ZMod r,
          (Tset.filter (fun cc => cc.1 ⟨0, ht⟩ = x)).card = r ^ ((t - 1 - A.card) + (t' - 1 - B.card)) := by
        intro x
        rw [← hcross_fiber x]
        congr 1
        ext ⟨c₁, c₂⟩
        simp only [Tset, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨heq, hA, hB⟩, hx⟩; exact ⟨hx, heq.symm.trans hx, hA, hB⟩
        · rintro ⟨hx1, hx2, hA, hB⟩; exact ⟨⟨hx1.trans hx2.symm, hA, hB⟩, hx1⟩
      calc ∑ x : ZMod r, (Tset.filter (fun cc => cc.1 ⟨0, ht⟩ = x)).card
          = ∑ _x : ZMod r, r ^ ((t - 1 - A.card) + (t' - 1 - B.card)) := Finset.sum_congr rfl fun x _ => hterm x
        _ = r * r ^ ((t - 1 - A.card) + (t' - 1 - B.card)) := by simp [ZMod.card]
        _ = r ^ (1 + (t - 1 - A.card) + (t' - 1 - B.card)) := by
            rw [show 1 + (t - 1 - A.card) + (t' - 1 - B.card) = ((t - 1 - A.card) + (t' - 1 - B.card)) + 1 by omega,
              pow_succ, mul_comm]
    refine ⟨htot_eq, fun x => ?_⟩
    rw [hcross_fiber x, htot_eq]
    push_cast
    rw [show 1 + (t - 1 - A.card) + (t' - 1 - B.card) = ((t - 1 - A.card) + (t' - 1 - B.card)) + 1 by omega,
      pow_succ]
    have hpow_ne : (r : ℚ) ^ ((t - 1 - A.card) + (t' - 1 - B.card)) ≠ 0 := pow_ne_zero _ hrneQ
    field_simp [hrneQ, hpow_ne]
  · -- Part 5: Individual resharing sub-share view (f|_A, (gᵢ|_B)_{i ∈ S})
    intro S hScard _hS0 w fullTotal
    let FullSet := univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
      (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
      (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
        ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))
    have hfull_fiber : ∀ x : ZMod r,
        (univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
          cfg.1 ⟨0, ht⟩ = x ∧ (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
          (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
            ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))).card =
        r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) := by
      intro x
      let Fset := univ.filter (fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) =>
          cfg.1 ⟨0, ht⟩ = x ∧ (∀ a ∈ A, evalCoeffs cfg.1 a = vA a) ∧
          (∀ i : S, cfg.2 i ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs cfg.1 i.1 ∧
            ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))
      let FA := univ.filter (fun c : Fin t → ZMod r => c ⟨0, ht⟩ = x ∧ ∀ a ∈ A, evalCoeffs c a = vA a)
      have hmaps : ∀ cfg ∈ Fset, cfg.1 ∈ FA := by
        intro cfg hcfg
        simp only [Fset, FA, mem_filter, mem_univ, true_and] at hcfg ⊢
        exact ⟨hcfg.1, hcfg.2.1⟩
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := FA) hmaps]
      have hinner : ∀ c_f ∈ FA, (Fset.filter (fun cfg => cfg.1 = c_f)).card = r ^ (t * (t' - 1 - B.card)) := by
        intro c_f hcf
        simp only [FA, mem_filter, mem_univ, true_and] at hcf
        let PiSet := Fintype.piFinset (fun i : S =>
          univ.filter (fun c : Fin t' → ZMod r =>
            c ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs c_f i.1 ∧
            ∀ b ∈ B, evalCoeffs c b = w i.1 b))
        have hbij : (Fset.filter (fun cfg => cfg.1 = c_f)).card = PiSet.card := by
          refine Finset.card_bij (fun cfg _ => cfg.2) ?_ ?_ ?_
          · intro cfg hcfg
            simp only [Fset, mem_filter, mem_univ, true_and] at hcfg
            simp only [PiSet, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
            intro i
            simpa [hcfg.2] using hcfg.1.2.2 i
          · intro cfg₁ h1 cfg₂ h2 heq
            simp only [mem_filter] at h1 h2
            exact Prod.ext (h1.2.trans h2.2.symm) heq
          · intro cg hcg
            simp only [PiSet, Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hcg
            refine ⟨(c_f, cg), ?_, rfl⟩
            simp only [Fset, mem_filter, mem_univ, true_and]
            exact ⟨⟨hcf.1, hcf.2, hcg⟩, trivial⟩
        rw [hbij, Fintype.card_piFinset]
        calc ∏ i : S, (univ.filter (fun c : Fin t' → ZMod r =>
              c ⟨0, ht'⟩ = frostLagrangeCoeff S i.1 * evalCoeffs c_f i.1 ∧
              ∀ b ∈ B, evalCoeffs c b = w i.1 b)).card
            = ∏ _i : S, r ^ (t' - 1 - B.card) :=
              Finset.prod_congr rfl fun i _ =>
                single_epoch_fiber_card ht' B hB0 hBcard (w i.1) (frostLagrangeCoeff S i.1 * evalCoeffs c_f i.1)
          _ = (r ^ (t' - 1 - B.card)) ^ S.card := by simp
          _ = r ^ (t * (t' - 1 - B.card)) := by rw [← pow_mul, hScard, mul_comm]
      calc ∑ c_f ∈ FA, (Fset.filter (fun cfg => cfg.1 = c_f)).card
          = ∑ _c_f ∈ FA, r ^ (t * (t' - 1 - B.card)) := Finset.sum_congr rfl hinner
        _ = FA.card * r ^ (t * (t' - 1 - B.card)) := by simp
        _ = r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) := by
            rw [single_epoch_fiber_card ht A hA0 hAcard vA x, pow_add]
    have hfull_tot : fullTotal = r ^ (1 + (t - 1 - A.card) + t * (t' - 1 - B.card)) := by
      dsimp only [fullTotal]
      change FullSet.card = _
      rw [Finset.card_eq_sum_card_fiberwise (f := fun cfg : (Fin t → ZMod r) × (S → Fin t' → ZMod r) => cfg.1 ⟨0, ht⟩)
        (t := univ) (fun _ _ => mem_univ _)]
      have hterm : ∀ x : ZMod r,
          (FullSet.filter (fun cfg => cfg.1 ⟨0, ht⟩ = x)).card =
          r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) := by
        intro x
        rw [← hfull_fiber x]
        congr 1
        ext cfg
        simp only [FullSet, mem_filter, mem_univ, true_and]
        tauto
      calc ∑ x : ZMod r, (FullSet.filter (fun cfg => cfg.1 ⟨0, ht⟩ = x)).card
          = ∑ _x : ZMod r, r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) :=
            Finset.sum_congr rfl fun x _ => hterm x
        _ = r * r ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) := by simp [ZMod.card]
        _ = r ^ (1 + (t - 1 - A.card) + t * (t' - 1 - B.card)) := by
            rw [show 1 + (t - 1 - A.card) + t * (t' - 1 - B.card) =
              ((t - 1 - A.card) + t * (t' - 1 - B.card)) + 1 by omega, pow_succ, mul_comm]
    refine ⟨hfull_tot, fun x => ⟨hfull_fiber x, ?_⟩⟩
    rw [hfull_fiber x, hfull_tot]
    push_cast
    rw [show 1 + (t - 1 - A.card) + t * (t' - 1 - B.card) =
      ((t - 1 - A.card) + t * (t' - 1 - B.card)) + 1 by omega, pow_succ]
    have hpow_ne : (r : ℚ) ^ ((t - 1 - A.card) + t * (t' - 1 - B.card)) ≠ 0 := pow_ne_zero _ hrneQ
    field_simp [hrneQ, hpow_ne]

end SchnorrMuSig2FROST
