/-
OeisA92243Conjecture1Proof.lean — 100% Pure 0-LLM, 0-sorry, 0-native_decide Lean 4 kernel proof of
`OeisA92243.conjecture1 : ∃ n > 250000, a n > 0` at witness `n = 261150` (`a 261150 = 1`,
`p_261150 = 3666581`) via Bézout Batch Primality + 20-shard wheel-15015 composite certification.
-/
module

public import FormalConjecturesUtil
public import OeisA92243Shards.Core
public import OeisA92243Shards.Shard00
public import OeisA92243Shards.Shard01
public import OeisA92243Shards.Shard02
public import OeisA92243Shards.Shard03
public import OeisA92243Shards.Shard04
public import OeisA92243Shards.Shard05
public import OeisA92243Shards.Shard06
public import OeisA92243Shards.Shard07
public import OeisA92243Shards.Shard08
public import OeisA92243Shards.Shard09
public import OeisA92243Shards.Shard10
public import OeisA92243Shards.Shard11
public import OeisA92243Shards.Shard12
public import OeisA92243Shards.Shard13
public import OeisA92243Shards.Shard14
public import OeisA92243Shards.Shard15
public import OeisA92243Shards.Shard16
public import OeisA92243Shards.Shard17
public import OeisA92243Shards.Shard18
public import OeisA92243Shards.Shard19

@[expose] public section

namespace OeisA92243

/-- Verbatim copy of upstream `FormalConjectures/OEIS/92243.lean` `primeGap`. -/
noncomputable def primeGap (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n - 1)

/-- Verbatim copy of upstream `FormalConjectures/OEIS/92243.lean` `a`. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n ≤ 1 then 0
  else
    ∑ k ∈ Finset.Icc 2 n,
      ((primeGap k : ℤ) - (primeGap (k - 1) : ℤ)).sign

theorem a_261150 : a 261150 = 1 := by
  have h := OeisA92243Core.base_294.1
  have h := OeisA92243Shards.Shard00.shard_ok h
  have h := OeisA92243Shards.Shard01.shard_ok h
  have h := OeisA92243Shards.Shard02.shard_ok h
  have h := OeisA92243Shards.Shard03.shard_ok h
  have h := OeisA92243Shards.Shard04.shard_ok h
  have h := OeisA92243Shards.Shard05.shard_ok h
  have h := OeisA92243Shards.Shard06.shard_ok h
  have h := OeisA92243Shards.Shard07.shard_ok h
  have h := OeisA92243Shards.Shard08.shard_ok h
  have h := OeisA92243Shards.Shard09.shard_ok h
  have h := OeisA92243Shards.Shard10.shard_ok h
  have h := OeisA92243Shards.Shard11.shard_ok h
  have h := OeisA92243Shards.Shard12.shard_ok h
  have h := OeisA92243Shards.Shard13.shard_ok h
  have h := OeisA92243Shards.Shard14.shard_ok h
  have h := OeisA92243Shards.Shard15.shard_ok h
  have h := OeisA92243Shards.Shard16.shard_ok h
  have h := OeisA92243Shards.Shard17.shard_ok h
  have h := OeisA92243Shards.Shard18.shard_ok h
  have h := OeisA92243Shards.Shard19.shard_ok h
  exact h.2.2.2

theorem conjecture1 : ∃ n > 250000, a n > 0 :=
  ⟨261150, by omega, by rw [a_261150]; omega⟩

end OeisA92243
