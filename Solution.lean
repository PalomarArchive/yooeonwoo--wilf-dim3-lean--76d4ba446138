/-
Copyright 2026 Eonwoo Yoo.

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

public import WilfDim3.Defs
public import WilfDim3.Proof

@[expose] public section

namespace WilfNumericalSemigroupConjecture

open AddSubmonoid

/-- **Fröberg–Gottlieb–Häggkvist Theorem** [FGH87, Theorem 20]: Every numerical semigroup
$S \le \mathbb{N}$ with embedding dimension $e(S) \le 3$ satisfies $c(S) \le e(S) \cdot n(S)$. -/
theorem wilf_conjecture_embedding_dim_le_three {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S)
    (he : embeddingDim S ≤ 3) :
    conductor S ≤ embeddingDim S * sporadicCount S := by
  rcases WilfProof.generator_cases hS he with hz | h₂ | h₃
  · simp [hz]
  · obtain ⟨a, b, ha', _, ha, hb, hd, gen⟩ := h₂
    rw [hd]
    exact WilfProof.two_generated hS ha hb ha' gen
  · obtain ⟨a, b, c, ha', hb', hc', ha, hb, hc, hd, gen⟩ := h₃
    rw [hd]
    exact WilfProof.three_generated hS ha hb hc ha' hb' hc' gen

end WilfNumericalSemigroupConjecture
