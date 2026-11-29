/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace AddSubmonoid

/-- An additive submonoid `S : AddSubmonoid ℕ` is a numerical semigroup when `ℕ \ S` is finite. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (S : Set ℕ)ᶜ.Finite

/-- Conductor $c(S) = \min\{c \in \mathbb{N} : \forall m \ge c,\, m \in S\}$. -/
noncomputable def conductor (S : AddSubmonoid ℕ) : ℕ :=
  sInf {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S}

/-- Embedding dimension $e(S) = |S_{>0} \setminus (S_{>0} + S_{>0})|$, counting minimal positive
generators of $S$. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) : ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}.ncard

end AddSubmonoid

namespace WilfNumericalSemigroupConjecture

open AddSubmonoid

/-- Count $n(S)$ of elements in $S$ strictly below `conductor S`. -/
noncomputable def sporadicCount (S : AddSubmonoid ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.range (conductor S)).filter (fun x => x ∈ S)).card

/-- **Fröberg–Gottlieb–Häggkvist Theorem** [FGH87, Theorem 20]: Every numerical semigroup
$S \le \mathbb{N}$ with embedding dimension $e(S) \le 3$ satisfies $c(S) \le e(S) \cdot n(S)$. -/
theorem wilf_conjecture_embedding_dim_le_three {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S)
    (he : embeddingDim S ≤ 3) :
    conductor S ≤ embeddingDim S * sporadicCount S := by
  sorry

end WilfNumericalSemigroupConjecture
