/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Exact Batch-Verification Soundness, Chained-Tweak Algebra, and Proactive Quorum-Rotation Invariants for BIP-340 Schnorr, MuSig2, and FROST

States nine unconditional algebraic, combinatorial, and information-theoretic theorems for
BIP-340 Schnorr batch verification, BIP-327 MuSig2 chained tweaks (`ePrint 2026/2128` algebraic core),
and RFC 9591 FROST threshold signing and proactive quorum rotation:
- **Thm 1 (Folklore / BIP-340 motivation):** Unrandomized BIP-340 batch forgery witness (`D₁ = +G₀`, `D₂ = -G₀`, accepted w.p. 1).
- **Thm 2 (Original):** Closed-form BIP-340 false-positive law `P(m) = (1/r)(1 - (-1/(r-1))^(m-1))` over `(ZMod r)ˣ`, independent of whether `δ₀ = 0`.
- **Thm 3 (Original):** Zero single-error acceptance `P(1) = 0`, unique global max `P(2) = 1/(r-1)`, parity oscillation, and `ZMod r` separation.
- **Thm 4 (BGR98 / Sch80 + original tightness pairing):** Tight separation between independent short randomizers (`≤ 1/M`, attained at `m = 2`) and Vandermonde powers (`≤ (k-1)/M`, attained via splitting polynomial).
- **Thm 5 (Formalizes):** BIP-327 / `ePrint 2026/2128` chained-tweak semidirect product `ℤˣ ⋉ ZMod r` and MuSig2-to-BIP-340 verification equivalence.
- **Thm 6 (Formalizes):** Naive MuSig2 rogue-key cancellation witness (with and without chained tweaks).
- **Thm 7 (Formalizes):** RFC 9591 FROST Lagrange interpolation, moment identities, and threshold signing correctness.
- **Thm 8 (Mixed):** Arbitrary `(t, n) → (t', n')` proactive quorum rotation preserving secret `x`, public key `Y`, and epoch-2 FROST verification.
- **Thm 9 (HJKY95 share-view secrecy, exact fiber counts):** Cross-epoch share-view independence (boundary uniqueness, uniform fiber cardinality in aggregate `(f|_A, g|_B)` and individual sub-share `(f|_A, (gᵢ|_B)_{i∈S})` views).

**Honest scope note:** Formalizes the algebraic, combinatorial, and information-theoretic core;
computational AGM+ROM game-hopping reductions under AOMDL (`ePrint 2026/2128`) are outside scope.
Theorem 9 models secret-share views only; the public key `Y = x • G₀`, Feldman/VSS commitments
(computational hiding only), and corrupted dealers' full resharing polynomials `g_a` are outside the view.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

def bip340Defect {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ P R : G) (e s : ZMod r) : G :=
  s • G₀ - (R + e • P)
def bip340BatchSum {r k : ℕ} (hk : 1 ≤ k) (δ : Fin k → ZMod r) (a : Fin (k - 1) → (ZMod r)ˣ) : ZMod r :=
  δ ⟨0, hk⟩ + ∑ j : Fin (k - 1), (a j : ZMod r) * δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩
def bip340BatchSumRaw {r k : ℕ} (hk : 1 ≤ k) (δ : Fin k → ZMod r) (a : Fin (k - 1) → ZMod r) : ZMod r :=
  δ ⟨0, hk⟩ + ∑ j : Fin (k - 1), a j * δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩
def bip340FPProb (r m : ℕ) : ℚ := (1 / (r : ℚ)) * (1 - (-1 / ((r : ℚ) - 1)) ^ (m - 1))
def vandermondeSum {r k : ℕ} (δ : Fin k → ZMod r) (a : ZMod r) : ZMod r := ∑ i : Fin k, a ^ i.val * δ i
def tweakComp {r : ℕ} (τ₂ τ₁ : ℤˣ × ZMod r) : ℤˣ × ZMod r :=
  (τ₂.1 * τ₁.1, ((τ₂.1 : ℤ) : ZMod r) * τ₁.2 + τ₂.2)
def tweakId {r : ℕ} : ℤˣ × ZMod r := (1, 0)
def tweakInv {r : ℕ} (τ : ℤˣ × ZMod r) : ℤˣ × ZMod r :=
  (τ.1⁻¹, -((((τ.1⁻¹ : ℤˣ) : ℤ) : ZMod r) * τ.2))
def tweakActSk {r : ℕ} (τ : ℤˣ × ZMod r) (d : ZMod r) : ZMod r := ((τ.1 : ℤ) : ZMod r) * d + τ.2
def tweakActPk {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G) (τ : ℤˣ × ZMod r) (Q : G) : G :=
  ((τ.1 : ℤ) : ZMod r) • Q + τ.2 • G₀
def tweakFold {r : ℕ} (ts : List (ℤˣ × ZMod r)) : ℤˣ × ZMod r :=
  ts.foldl (fun acc τ => tweakComp τ acc) tweakId
noncomputable def frostLagrangeCoeff {r : ℕ} [Fact (Nat.Prime r)] (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  ∏ j ∈ S.erase i, j / (j - i)
def evalCoeffs {r t : ℕ} (c : Fin t → ZMod r) (x : ZMod r) : ZMod r := ∑ k : Fin t, c k * x ^ k.val
noncomputable def polyOfCoeffs {r t : ℕ} (c : Fin t → ZMod r) : Polynomial (ZMod r) :=
  ∑ k : Fin t, Polynomial.C (c k) * Polynomial.X ^ k.val

/-- **Theorem 1.** Unrandomized BIP-340 batch verification forgery witness (`a₁ = a₂ = 1`). -/
theorem bip340_unrandomized_batch_forgery_witness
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
      (∑ i : Fin 2, s i) • G₀ = (∑ i : Fin 2, R i) + ∑ i : Fin 2, (e i) • P i) := by sorry

/-- **Theorem 2.** Exact closed-form BIP-340 batch false-positive probability over `(ZMod r)ˣ`. -/
theorem bip340_batch_exact_fp_closed_form
    {r k : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (hk : 1 ≤ k)
    (δ : Fin k → ZMod r) (hm : 1 ≤ (univ.filter (fun i : Fin k => δ i ≠ 0)).card) :
    let m := (univ.filter (fun i : Fin k => δ i ≠ 0)).card
    Fintype.card (Fin (k - 1) → (ZMod r)ˣ) = (r - 1) ^ (k - 1) ∧
    (((univ.filter (fun a : Fin (k - 1) → (ZMod r)ˣ => bip340BatchSum hk δ a = 0)).card : ℚ) /
      (((r : ℚ) - 1) ^ (k - 1)) = bip340FPProb r m) ∧
    (∀ {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G), G₀ ≠ 0 →
      ∀ a : Fin (k - 1) → (ZMod r)ˣ,
        (δ ⟨0, hk⟩ • G₀ + ∑ j : Fin (k - 1), (a j : ZMod r) • (δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩ • G₀) = 0) ↔
          bip340BatchSum hk δ a = 0) := by sorry

/-- **Theorem 3.** Zero single-error acceptance, unique global max at `m = 2`, parity oscillation, and `ZMod r` separation. -/
theorem bip340_batch_zero_single_error_and_unique_max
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
            bip340BatchSumRaw (Nat.le_trans (Nat.le_succ 1) hk) δ a = 0)).card : ℚ) / ((r : ℚ) ^ (k - 1)) = 1 / (r : ℚ))) := by sorry

/-- **Theorem 4.** Tight separation between independent short randomizers and Vandermonde power batching. -/
theorem short_randomizer_vs_vandermonde_tight_separation
    {r k : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (hk : 1 ≤ k)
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
      ((S.filter (fun a => vandermondeSum δ a = 0)).card : ℚ) / (S.card : ℚ) = ((k - 1 : ℕ) : ℚ) / (S.card : ℚ)) := by sorry

/-- **Theorem 5.** BIP-327 / `ePrint 2026/2128` chained-tweak semidirect product `ℤˣ ⋉ ZMod r` and MuSig2 equivalence. -/
theorem bip327_tweak_semidirect_product_homomorphism
    {r : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r)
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
      ((∑ i : Fin n, s_part i) + e * acc.2) • G₀ = R + e • Q_eff) := by sorry

/-- **Theorem 6.** Classic rogue-key cancellation witness under naive MuSig2 key aggregation (`aᵢ = 1`). -/
theorem musig2_naive_rogue_key_cancellation_witness
    {r n : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r)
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
    ((∑ j ∈ univ.erase adv, P_honest j) ≠ 0 → P adv ≠ d_adv • G₀) := by sorry

/-- **Theorem 7.** RFC 9591 FROST Lagrange interpolation, moment identities, and threshold signing correctness. -/
theorem frost_lagrange_signing_correctness
    {r t : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (ht : 1 ≤ t)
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
      (∑ i ∈ S, z i) • G₀ = (∑ i ∈ S, (D i + (ρ i) • E i)) + c • ((f.eval 0) • G₀)) := by sorry

/-- **Theorem 8.** Arbitrary `(t, n) → (t', n')` FROST proactive quorum rotation preserving secret, public key, and epoch-2 signing. -/
theorem frost_quorum_rotation_secret_preservation
    {r t t' : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (ht : 1 ≤ t) (ht' : 1 ≤ t')
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G] (G₀ : G)
    (f : Polynomial (ZMod r)) (hf : f.degree < (t : WithBot ℕ))
    (S : Finset (ZMod r)) (hScard : S.card = t) (hS0 : (0 : ZMod r) ∉ S)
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
        (∑ j ∈ S', z' j) • G₀ = R' + c' • Y)) := by sorry

open Classical in
/-- **Theorem 9.** Cross-epoch share-view secrecy (boundary uniqueness and uniform fibers for aggregate `(f|_A, g|_B)` and individual sub-share `(f|_A, (gᵢ|_B)_{i∈S})` views; secret-share view only, excluding `Y`, VSS commitments, and corrupted dealers' own polynomials). -/
theorem frost_cross_epoch_perfect_hiding
    {r t t' : ℕ} [Fact (Nat.Prime r)] (hr2 : 2 < r) (ht : 1 ≤ t) (ht' : 1 ≤ t')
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
            ∀ b ∈ B, evalCoeffs (cfg.2 i) b = w i.1 b))).card : ℚ) / (fullTotal : ℚ) = 1 / (r : ℚ))) := by sorry

end SchnorrMuSig2FROST
