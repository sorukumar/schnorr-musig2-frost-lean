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
# Core Definitions (shared with `Challenge.lean`)

Exact mirror of all definitions used in the nine theorem statements of `Challenge.lean`.
Every definition here is identical up to whitespace to the copy inside `Challenge.lean`, so the two
modules elaborate the theorem signatures to definitionally identical terms.
-/

@[expose] public section

namespace SchnorrMuSig2FROST

open scoped BigOperators
open Finset

def bip340Defect {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ P R : G) (e s : ZMod r) : G :=
  s • G₀ - (R + e • P)

def bip340BatchSum {r k : ℕ} (hk : 1 ≤ k) (δ : Fin k → ZMod r)
    (a : Fin (k - 1) → (ZMod r)ˣ) : ZMod r :=
  δ ⟨0, hk⟩ + ∑ j : Fin (k - 1), (a j : ZMod r) * δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩

def bip340BatchSumRaw {r k : ℕ} (hk : 1 ≤ k) (δ : Fin k → ZMod r)
    (a : Fin (k - 1) → ZMod r) : ZMod r :=
  δ ⟨0, hk⟩ + ∑ j : Fin (k - 1), a j * δ ⟨j.val + 1, Nat.lt_sub_iff_add_lt.mp j.isLt⟩

def bip340FPProb (r m : ℕ) : ℚ :=
  (1 / (r : ℚ)) * (1 - (-1 / ((r : ℚ) - 1)) ^ (m - 1))

def vandermondeSum {r k : ℕ} (δ : Fin k → ZMod r) (a : ZMod r) : ZMod r :=
  ∑ i : Fin k, a ^ i.val * δ i

def tweakComp {r : ℕ} (τ₂ τ₁ : ℤˣ × ZMod r) : ℤˣ × ZMod r :=
  (τ₂.1 * τ₁.1, ((τ₂.1 : ℤ) : ZMod r) * τ₁.2 + τ₂.2)

def tweakId {r : ℕ} : ℤˣ × ZMod r := (1, 0)

def tweakInv {r : ℕ} (τ : ℤˣ × ZMod r) : ℤˣ × ZMod r :=
  (τ.1⁻¹, -((((τ.1⁻¹ : ℤˣ) : ℤ) : ZMod r) * τ.2))

def tweakActSk {r : ℕ} (τ : ℤˣ × ZMod r) (d : ZMod r) : ZMod r :=
  ((τ.1 : ℤ) : ZMod r) * d + τ.2

def tweakActPk {r : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    (G₀ : G) (τ : ℤˣ × ZMod r) (Q : G) : G :=
  ((τ.1 : ℤ) : ZMod r) • Q + τ.2 • G₀

def tweakFold {r : ℕ} (ts : List (ℤˣ × ZMod r)) : ℤˣ × ZMod r :=
  ts.foldl (fun acc τ => tweakComp τ acc) tweakId

noncomputable def frostLagrangeCoeff {r : ℕ} [Fact (Nat.Prime r)]
    (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  ∏ j ∈ S.erase i, j / (j - i)

def evalCoeffs {r t : ℕ} (c : Fin t → ZMod r) (x : ZMod r) : ZMod r :=
  ∑ k : Fin t, c k * x ^ k.val

noncomputable def polyOfCoeffs {r t : ℕ} (c : Fin t → ZMod r) : Polynomial (ZMod r) :=
  ∑ k : Fin t, Polynomial.C (c k) * Polynomial.X ^ k.val

end SchnorrMuSig2FROST
