/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import SchnorrMuSig2FROST.Defs
import Mathlib.Tactic

/-!
# Theorem 5: BIP-327 / `ePrint 2026/2128` Chained-Tweak Semidirect Product & MuSig2 Equivalence

Proves `bip327_tweak_semidirect_product_homomorphism_proof`: formalizes plain BIP-32 tweaks and
Taproot x-only tweaks as the affine semidirect product `ℤˣ ⋉ ZMod r`, proves the group laws,
action homomorphisms, exact fold preservation on public and secret keys, and exact equivalence of
tweaked MuSig2 aggregate signatures (both honest and arbitrary `PartialSigVerify`-valid partial
signatures) with single-signer BIP-340 Schnorr verification.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

private lemma unit_int_mul_cast {r : ℕ} (g₂ g₁ : ℤˣ) :
    (((g₂ * g₁ : ℤˣ) : ℤ) : ZMod r) = ((g₂ : ℤ) : ZMod r) * ((g₁ : ℤ) : ZMod r) := by
  rw [Units.val_mul, Int.cast_mul]

private lemma unit_int_inv_mul_cast {r : ℕ} (g : ℤˣ) :
    ((((g⁻¹ : ℤˣ) : ℤ) : ZMod r)) * ((g : ℤ) : ZMod r) = 1 := by
  rw [← unit_int_mul_cast, inv_mul_cancel, Units.val_one, Int.cast_one]

private lemma unit_int_mul_inv_cast {r : ℕ} (g : ℤˣ) :
    ((g : ℤ) : ZMod r) * ((((g⁻¹ : ℤˣ) : ℤ) : ZMod r)) = 1 := by
  rw [← unit_int_mul_cast, mul_inv_cancel, Units.val_one, Int.cast_one]

lemma tweakActSk_comp {r : ℕ} (τ₂ τ₁ : ℤˣ × ZMod r) (d : ZMod r) :
    tweakActSk τ₂ (tweakActSk τ₁ d) = tweakActSk (tweakComp τ₂ τ₁) d := by
  simp only [tweakActSk, tweakComp, unit_int_mul_cast]
  ring

lemma tweakActPk_comp {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ : G) (τ₂ τ₁ : ℤˣ × ZMod r) (Q : G) :
    tweakActPk G₀ τ₂ (tweakActPk G₀ τ₁ Q) = tweakActPk G₀ (tweakComp τ₂ τ₁) Q := by
  simp only [tweakActPk, tweakComp, unit_int_mul_cast, smul_add, smul_smul, add_smul, add_assoc]

lemma tweakActPk_smul {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ : G) (τ : ℤˣ × ZMod r) (d : ZMod r) :
    tweakActPk G₀ τ (d • G₀) = (tweakActSk τ d) • G₀ := by
  simp only [tweakActPk, tweakActSk, add_smul, smul_smul]

private lemma foldl_tweakActSk_aux {r : ℕ} (ts : List (ℤˣ × ZMod r))
    (acc : ℤˣ × ZMod r) (d₀ : ZMod r) :
    ts.foldl (fun d τ => tweakActSk τ d) (tweakActSk acc d₀) =
      tweakActSk (ts.foldl (fun a τ => tweakComp τ a) acc) d₀ := by
  induction ts generalizing acc with
  | nil => rfl
  | cons τ rest ih =>
    simp only [List.foldl_cons]
    rw [tweakActSk_comp]
    exact ih (tweakComp τ acc)

private lemma foldl_tweakActPk_aux {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ : G) (ts : List (ℤˣ × ZMod r)) (acc : ℤˣ × ZMod r) (Q₀ : G) :
    ts.foldl (fun Q τ => tweakActPk G₀ τ Q) (tweakActPk G₀ acc Q₀) =
      tweakActPk G₀ (ts.foldl (fun a τ => tweakComp τ a) acc) Q₀ := by
  induction ts generalizing acc with
  | nil => rfl
  | cons τ rest ih =>
    simp only [List.foldl_cons]
    rw [tweakActPk_comp]
    exact ih (tweakComp τ acc)

lemma foldl_tweakActSk {r : ℕ} (ts : List (ℤˣ × ZMod r)) (d₀ : ZMod r) :
    ts.foldl (fun d τ => tweakActSk τ d) d₀ = tweakActSk (tweakFold ts) d₀ := by
  have hid : tweakActSk (r := r) tweakId d₀ = d₀ := by simp [tweakActSk, tweakId]
  simpa only [tweakFold, hid] using foldl_tweakActSk_aux ts tweakId d₀

lemma foldl_tweakActPk {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ : G) (ts : List (ℤˣ × ZMod r)) (Q₀ : G) :
    ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q₀ = tweakActPk G₀ (tweakFold ts) Q₀ := by
  have hid : tweakActPk (r := r) G₀ tweakId Q₀ = Q₀ := by simp [tweakActPk, tweakId]
  simpa only [tweakFold, hid] using foldl_tweakActPk_aux G₀ ts tweakId Q₀

theorem bip327_tweak_semidirect_product_homomorphism_proof
    {r : ℕ} [Fact (Nat.Prime r)] (_hr2 : 2 < r)
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G) :
    (∀ τ₁ τ₂ τ₃ : ℤˣ × ZMod r, tweakComp τ₃ (tweakComp τ₂ τ₁) = tweakComp (tweakComp τ₃ τ₂) τ₁) ∧
    (∀ τ : ℤˣ × ZMod r, tweakComp tweakId τ = τ ∧ tweakComp τ tweakId = τ ∧
      tweakComp (tweakInv τ) τ = tweakId ∧ tweakComp τ (tweakInv τ) = tweakId) ∧
    (∀ (τ₁ τ₂ : ℤˣ × ZMod r) (d : ZMod r) (Q : G),
      tweakActSk τ₂ (tweakActSk τ₁ d) = tweakActSk (tweakComp τ₂ τ₁) d ∧
      tweakActPk G₀ τ₂ (tweakActPk G₀ τ₁ Q) = tweakActPk G₀ (tweakComp τ₂ τ₁) Q ∧
      tweakActPk G₀ τ₁ (d • G₀) = (tweakActSk τ₁ d) • G₀) ∧
    (∀ (ts : List (ℤˣ × ZMod r)) (d₀ : ZMod r) (Q₀ : G),
      ts.foldl (fun d τ => tweakActSk τ d) d₀ = tweakActSk (tweakFold ts) d₀ ∧
      ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q₀ = tweakActPk G₀ (tweakFold ts) Q₀) ∧
    (∀ {n : ℕ} (d a k₁ k₂ : Fin n → ZMod r) (b e : ZMod r) (ts : List (ℤˣ × ZMod r)) (g_final : ℤˣ),
      let P : Fin n → G := fun i => (d i) • G₀
      let Q₀ : G := ∑ i : Fin n, (a i) • P i
      let Q_eff : G := tweakActPk G₀ (g_final, (0 : ZMod r)) (ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q₀)
      let d_eff : ZMod r := tweakActSk (g_final, (0 : ZMod r))
        (ts.foldl (fun acc τ => tweakActSk τ acc) (∑ i : Fin n, a i * d i))
      let acc := tweakComp (g_final, (0 : ZMod r)) (tweakFold ts)
      let R : G := (∑ i : Fin n, (k₁ i) • G₀) + b • (∑ i : Fin n, (k₂ i) • G₀)
      let s_part : Fin n → ZMod r := fun i => k₁ i + b * k₂ i + e * ((acc.1 : ℤ) : ZMod r) * a i * d i
      let s_agg : ZMod r := (∑ i : Fin n, s_part i) + e * acc.2
      d_eff • G₀ = Q_eff ∧
      (∀ i : Fin n, (s_part i) • G₀ = ((k₁ i) • G₀ + b • ((k₂ i) • G₀)) + (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i) ∧
      s_agg • G₀ = R + e • Q_eff) ∧
    (∀ {n : ℕ} (P R₁ R₂ : Fin n → G) (a s_part : Fin n → ZMod r) (b e : ZMod r)
      (ts : List (ℤˣ × ZMod r)) (g_final : ℤˣ),
      let Q₀ : G := ∑ i : Fin n, (a i) • P i
      let Q_eff : G := tweakActPk G₀ (g_final, (0 : ZMod r)) (ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q₀)
      let acc := tweakComp (g_final, (0 : ZMod r)) (tweakFold ts)
      let R : G := (∑ i : Fin n, R₁ i) + b • (∑ i : Fin n, R₂ i)
      (∀ i : Fin n, (s_part i) • G₀ = (R₁ i + b • R₂ i) + (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i) →
      ((∑ i : Fin n, s_part i) + e * acc.2) • G₀ = R + e • Q_eff) := by
  have hagg : ∀ {n : ℕ} (P R₁ R₂ : Fin n → G) (a s_part : Fin n → ZMod r) (b e : ZMod r)
      (ts : List (ℤˣ × ZMod r)) (g_final : ℤˣ),
      let Q₀ : G := ∑ i : Fin n, (a i) • P i
      let Q_eff : G := tweakActPk G₀ (g_final, (0 : ZMod r)) (ts.foldl (fun Q τ => tweakActPk G₀ τ Q) Q₀)
      let acc := tweakComp (g_final, (0 : ZMod r)) (tweakFold ts)
      let R : G := (∑ i : Fin n, R₁ i) + b • (∑ i : Fin n, R₂ i)
      (∀ i : Fin n, (s_part i) • G₀ = (R₁ i + b • R₂ i) + (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i) →
      ((∑ i : Fin n, s_part i) + e * acc.2) • G₀ = R + e • Q_eff := by
    intro n P R₁ R₂ a s_part b e ts g_final Q₀ Q_eff acc R hpart
    have hQeff : Q_eff = ((acc.1 : ℤ) : ZMod r) • Q₀ + acc.2 • G₀ := by
      dsimp only [Q_eff, acc]
      rw [foldl_tweakActPk, tweakActPk_comp]
      rfl
    calc ((∑ i : Fin n, s_part i) + e * acc.2) • G₀
        = (∑ i : Fin n, (s_part i) • G₀) + (e * acc.2) • G₀ := by
          rw [add_smul, Finset.sum_smul]
      _ = (∑ i : Fin n, ((R₁ i + b • R₂ i) + (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i)) + (e * acc.2) • G₀ := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => hpart i
      _ = ((∑ i : Fin n, R₁ i) + ∑ i : Fin n, b • R₂ i) +
            ((∑ i : Fin n, (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i) + (e * acc.2) • G₀) := by
          simp only [Finset.sum_add_distrib, add_assoc]
      _ = R + ((e * ((acc.1 : ℤ) : ZMod r)) • (∑ i : Fin n, (a i) • P i) + (e * acc.2) • G₀) := by
          congr 1
          · simp only [R, Finset.smul_sum]
          · congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, show e * a i * ((acc.1 : ℤ) : ZMod r) = (e * ((acc.1 : ℤ) : ZMod r)) * a i by ring]
      _ = R + e • Q_eff := by
          rw [hQeff]
          simp only [Q₀, smul_add, smul_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, hagg⟩
  · intro τ₁ τ₂ τ₃
    refine Prod.ext (mul_assoc τ₃.1 τ₂.1 τ₁.1).symm ?_
    simp only [tweakComp, unit_int_mul_cast]
    ring
  · intro τ
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Prod.ext (one_mul τ.1) ?_
      simp [tweakComp, tweakId]
    · refine Prod.ext (mul_one τ.1) ?_
      simp [tweakComp, tweakId]
    · refine Prod.ext (inv_mul_cancel τ.1) ?_
      simp only [tweakComp, tweakInv, tweakId, add_neg_cancel]
    · refine Prod.ext (mul_inv_cancel τ.1) ?_
      simp only [tweakComp, tweakInv, tweakId, mul_neg, ← mul_assoc, unit_int_mul_inv_cast,
        one_mul, neg_add_cancel]
  · intro τ₁ τ₂ d Q
    exact ⟨tweakActSk_comp τ₂ τ₁ d, tweakActPk_comp G₀ τ₂ τ₁ Q, tweakActPk_smul G₀ τ₁ d⟩
  · intro ts d₀ Q₀
    exact ⟨foldl_tweakActSk ts d₀, foldl_tweakActPk G₀ ts Q₀⟩
  · intro n d a k₁ k₂ b e ts g_final P Q₀ Q_eff d_eff acc R s_part s_agg
    have hQ₀ : Q₀ = (∑ i : Fin n, a i * d i) • G₀ := by
      simp only [Q₀, P, Finset.sum_smul, mul_smul]
    have hdeff : d_eff • G₀ = Q_eff := by
      dsimp only [d_eff, Q_eff]
      rw [foldl_tweakActSk, foldl_tweakActPk, tweakActSk_comp, tweakActPk_comp, hQ₀, tweakActPk_smul]
    have hpart : ∀ i : Fin n,
        (s_part i) • G₀ = ((k₁ i) • G₀ + b • ((k₂ i) • G₀)) + (e * a i * ((acc.1 : ℤ) : ZMod r)) • P i := by
      intro i
      dsimp only [s_part, P]
      rw [add_smul, add_smul, mul_smul, smul_smul]
      congr 1
      rw [show e * ((acc.1 : ℤ) : ZMod r) * a i * d i = (e * a i * ((acc.1 : ℤ) : ZMod r)) * d i by ring]
      exact mul_smul _ _ _
    refine ⟨hdeff, hpart, ?_⟩
    exact hagg P (fun i => (k₁ i) • G₀) (fun i => (k₂ i) • G₀) a s_part b e ts g_final hpart

end SchnorrMuSig2FROST
