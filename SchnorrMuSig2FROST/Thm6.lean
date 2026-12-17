/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import SchnorrMuSig2FROST.Thm5
import Mathlib.Tactic

/-!
# Theorem 6: Classic Rogue-Key Cancellation Witness Under Naive MuSig2 Key Aggregation

Proves `musig2_naive_rogue_key_cancellation_witness_proof`: under naive sum aggregation (`aᵢ = 1`),
a single adversarial signer submitting `P_adv = d_adv • G₀ - ∑_{j ≠ adv} P_honest j` collapses
`Q_agg = d_adv • G₀` and forges valid BIP-340 signatures for arbitrary challenges `e` and arbitrary
chained BIP-32/Taproot tweaks without knowing any honest signer's secret key.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

theorem musig2_naive_rogue_key_cancellation_witness_proof
    {r n : ℕ} [Fact (Nat.Prime r)] (_hr2 : 2 < r)
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G)
    (adv : Fin n) (P_honest : Fin n → G) (d_adv : ZMod r) :
    let P : Fin n → G := fun i => if i = adv then d_adv • G₀ - ∑ j ∈ univ.erase adv, P_honest j else P_honest i
    let Q_agg : G := ∑ i : Fin n, P i
    Q_agg = d_adv • G₀ ∧
    (∀ (k e : ZMod r), (k + e * d_adv) • G₀ = k • G₀ + e • Q_agg) ∧
    (∀ (ts : List (ℤˣ × ZMod r)) (g_final : ℤˣ) (k e : ZMod r),
      let acc := tweakComp (g_final, (0 : ZMod r)) (tweakFold ts)
      let Q_eff := tweakActPk G₀ (g_final, (0 : ZMod r)) (ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q_agg)
      (k + e * tweakActSk acc d_adv) • G₀ = k • G₀ + e • Q_eff) ∧
    ((∑ j ∈ univ.erase adv, P_honest j) ≠ 0 → P adv ≠ d_adv • G₀) := by
  intro P Q_agg
  have hQagg : Q_agg = d_adv • G₀ := by
    dsimp only [Q_agg]
    rw [← Finset.add_sum_erase _ _ (mem_univ adv)]
    have hrest : ∑ j ∈ univ.erase adv, P j = ∑ j ∈ univ.erase adv, P_honest j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ adv := (mem_erase.mp hj).1
      simp [P, hne]
    rw [hrest]
    simp [P]
  refine ⟨hQagg, ?_, ?_, ?_⟩
  · intro k e
    rw [hQagg, add_smul, mul_smul]
  · intro ts g_final k e acc Q_eff
    have hQeff : Q_eff = (tweakActSk acc d_adv) • G₀ := by
      dsimp only [Q_eff, acc]
      rw [foldl_tweakActPk, tweakActPk_comp, hQagg, tweakActPk_smul]
    rw [hQeff, add_smul, mul_smul]
  · intro hne heq
    simp only [P, ↓reduceIte] at heq
    exact hne (sub_eq_self.mp heq)

end SchnorrMuSig2FROST
