/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import SchnorrMuSig2FROST.Thm7
import Mathlib.Tactic

/-!
# Theorem 8: Arbitrary `(t, n) → (t', n')` FROST Proactive Quorum Rotation Secret Preservation

Proves `frost_quorum_rotation_secret_preservation_proof`: for any threshold change `(t, n) → (t', n')`
and any old `t`-quorum `S` resharing to any new participant set `P'` (possibly completely disjoint),
the aggregate resharing polynomial `g_agg = ∑_{i ∈ S} g_i` has degree `< t'` and `g_agg(0) = x`,
every new `t'`-quorum `S' ⊆ P'` reconstructs the exact same group secret `x` and public key `Y`,
and epoch-2 FROST signatures verify directly under the unchanged public key `Y`.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

theorem frost_quorum_rotation_secret_preservation_proof
    {r t t' : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (_ht : 1 ≤ t) (ht' : 1 ≤ t')
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G)
    (f : Polynomial (ZMod r)) (hf : f.degree < (t : WithBot ℕ))
    (S : Finset (ZMod r)) (hScard : S.card = t) (_hS0 : (0 : ZMod r) ∉ S)
    (P' : Finset (ZMod r)) (hP'0 : (0 : ZMod r) ∉ P')
    (g : ZMod r → Polynomial (ZMod r))
    (hg_deg : ∀ i ∈ S, (g i).degree < (t' : WithBot ℕ))
    (hg_zero : ∀ i ∈ S, (g i).eval 0 = frostLagrangeCoeff S i * f.eval i) :
    let x : ZMod r := f.eval 0; let Y : G := x • G₀
    let g_agg : Polynomial (ZMod r) := ∑ i ∈ S, g i
    let s' : ZMod r → ZMod r := fun j => ∑ i ∈ S, (g i).eval j
    g_agg.degree < (t' : WithBot ℕ) ∧ g_agg.eval 0 = x ∧ (∀ j : ZMod r, s' j = g_agg.eval j) ∧
    (∑ i ∈ S, ((g i).eval 0) • G₀ = Y) ∧
    (∀ S' : Finset (ZMod r), S' ⊆ P' → S'.card = t' →
      (∑ j ∈ S', frostLagrangeCoeff S' j * s' j = x) ∧
      (∑ j ∈ S', frostLagrangeCoeff S' j • ((s' j) • G₀) = Y) ∧
      (∀ (d' e' ρ' : ZMod r → ZMod r) (c' : ZMod r),
        let R' : G := ∑ j ∈ S', ((d' j) • G₀ + (ρ' j) • ((e' j) • G₀))
        let z' : ZMod r → ZMod r := fun j => d' j + ρ' j * e' j + frostLagrangeCoeff S' j * s' j * c'
        (∑ j ∈ S', z' j) • G₀ = R' + c' • Y)) := by
  intro x Y g_agg s'
  have hg_agg_deg : g_agg.degree < (t' : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le S g).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe t')).mpr hg_deg
  have hg_agg_eval : ∀ j : ZMod r, s' j = g_agg.eval j := by
    intro j
    dsimp only [s', g_agg]
    rw [Polynomial.eval_finsetSum]
  have hg_agg_zero : g_agg.eval 0 = x := by
    rw [← hg_agg_eval 0]
    dsimp only [s', x]
    calc ∑ i ∈ S, (g i).eval 0
        = ∑ i ∈ S, frostLagrangeCoeff S i * f.eval i := Finset.sum_congr rfl fun i hi => hg_zero i hi
      _ = f.eval 0 := frost_shamir_reconstruct hf hScard
  have hvss : ∑ i ∈ S, ((g i).eval 0) • G₀ = Y := by
    rw [← Finset.sum_smul]
    dsimp only [Y]
    congr 1
    calc ∑ i ∈ S, (g i).eval 0
        = g_agg.eval 0 := hg_agg_eval 0
      _ = x := hg_agg_zero
  refine ⟨hg_agg_deg, hg_agg_zero, hg_agg_eval, hvss, ?_⟩
  intro S' hS'P' hS'card
  have hS'0 : (0 : ZMod r) ∉ S' := fun h => hP'0 (hS'P' h)
  have hrec' : ∑ j ∈ S', frostLagrangeCoeff S' j * s' j = x := by
    calc ∑ j ∈ S', frostLagrangeCoeff S' j * s' j
        = ∑ j ∈ S', frostLagrangeCoeff S' j * g_agg.eval j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hg_agg_eval j]
      _ = g_agg.eval 0 := frost_shamir_reconstruct hg_agg_deg hS'card
      _ = x := hg_agg_zero
  refine ⟨hrec', ?_, ?_⟩
  · calc ∑ j ∈ S', frostLagrangeCoeff S' j • ((s' j) • G₀)
        = ∑ j ∈ S', (frostLagrangeCoeff S' j * s' j) • G₀ :=
          Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm
      _ = (∑ j ∈ S', frostLagrangeCoeff S' j * s' j) • G₀ := Finset.sum_smul.symm
      _ = Y := by rw [hrec']
  · intro d' e' ρ' c' R' z'
    have h7 := (frost_lagrange_signing_correctness_proof hr2 ht' G₀ g_agg hg_agg_deg S' hS'card hS'0).2.2.2.2.1 d' e' ρ' c'
    have h7_eq := h7.2
    rw [hg_agg_zero] at h7_eq
    convert h7_eq using 3
    simp only [z', hg_agg_eval]

end SchnorrMuSig2FROST
