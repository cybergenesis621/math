module

public import Erdos36Lower.Cert
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open BigOperators

namespace Erdos36

/-! ## Section 4a: Discrete Node & Chunk Sum Unrolling -/

lemma nat_sub_cast_eq_max (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - (b : ℝ)) 0 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left]
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    linarith
  · have hlt : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero, max_eq_right]
    have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
    linarith

lemma absDiff_cast_eq (a b : ℕ) :
    ((absDiff a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
      linarith
  · have hba : b ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le hba, add_zero, Nat.cast_sub hba, abs_of_nonneg]
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    linarith

lemma sum12Nat_eq (f : ℕ → ℕ) : sum12Nat f = ∑ k ∈ Finset.range 12, f k := by
  unfold sum12Nat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma brecOn_succ_eq {α : Type} (F : ∀ n, Nat.below (motive := fun _ => α) n → α) (m : Nat) :
    ∃ b : Nat.below (motive := fun _ => α) m,
      Nat.brecOn (motive := fun _ => α) (m + 1) F = F (m + 1) ⟨Nat.brecOn (motive := fun _ => α) m F, b⟩ :=
  ⟨_, rfl⟩

private lemma list_brecOn_cons_eq {β α : Type} (F : ∀ l : List β, List.below (motive := fun _ => α) l → α) (a : β) (l : List β) :
    ∃ b : List.below (motive := fun _ => α) l,
      List.brecOn (motive := fun _ => α) (a :: l) F = F (a :: l) ⟨List.brecOn (motive := fun _ => α) l F, b⟩ :=
  ⟨_, rfl⟩

private lemma trigDot_cons_eq (jOff m a b c d p n : ℕ) (l1 l2 l3 l4 : List ℕ) :
    trigDot jOff m (a :: l1) (b :: l2) (c :: l3) (d :: l4) p n =
    trigDot jOff (m + 1) l1 l2 l3 l4
      (p + a * cosU (m * jOff) + b * SC_val + c * sinU (m * jOff) + d * SC_val)
      (n + b * cosU (m * jOff) + a * SC_val + d * sinU (m * jOff) + c * SC_val) := by
  obtain ⟨bs, hbs⟩ := list_brecOn_cons_eq (trigDot._f jOff) a l1
  delta trigDot
  rw [hbs]

private lemma jqLoop_succ_eq (a0p a0n a1p a1n a2p a2n eq_i : ℕ)
    (bps bns gps gns : List ℕ) (m j acc : ℕ) :
    jqLoop a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns (m + 1) j acc =
    jqLoop a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns m (j + 1)
      (acc + jqNode a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns j) := by
  obtain ⟨b, hb⟩ := brecOn_succ_eq (jqLoop._f a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns) m
  delta jqLoop
  rw [hb]

private lemma jpLoop_succ_eq (l0p l0n lzp lzn ep_i : ℕ)
    (ups uns vps vns : List ℕ) (m j acc : ℕ) :
    jpLoop l0p l0n lzp lzn ep_i ups uns vps vns (m + 1) j acc =
    jpLoop l0p l0n lzp lzn ep_i ups uns vps vns m (j + 1)
      (acc + jpNode l0p l0n lzp lzn ep_i ups uns vps vns j) := by
  obtain ⟨b, hb⟩ := brecOn_succ_eq (jpLoop._f l0p l0n lzp lzn ep_i ups uns vps vns) m
  delta jpLoop
  rw [hb]

private lemma trigDot_eq_sum (jOff : ℕ) :
    ∀ (m : ℕ) (l1 l2 l3 l4 : List ℕ),
      l1.length = l2.length → l1.length = l3.length → l1.length = l4.length →
      ∀ (p n : ℕ),
        (((trigDot jOff m l1 l2 l3 l4 p n).1 : ℝ) - ((trigDot jOff m l1 l2 l3 l4 p n).2 : ℝ)) / (SC_val : ℝ) =
        ((p : ℝ) - (n : ℝ)) / (SC_val : ℝ) +
        ∑ k ∈ Finset.range l1.length,
          (((l1.getD k 0 : ℝ) - (l2.getD k 0 : ℝ)) * (((cosU ((m + k) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)) +
           ((l3.getD k 0 : ℝ) - (l4.getD k 0 : ℝ)) * (((sinU ((m + k) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ))) := by
  intro m l1
  induction l1 generalizing m with
  | nil =>
    intro l2 l3 l4 _ _ _ p n
    have htd : trigDot jOff m [] l2 l3 l4 p n = (p, n) := rfl
    rw [htd]
    simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
  | cons a l1 ih =>
    intro l2 l3 l4 h2 h3 h4 p n
    cases l2 with
    | nil => simp only [List.length_cons, List.length_nil] at h2; omega
    | cons b l2 =>
      cases l3 with
      | nil => simp only [List.length_cons, List.length_nil] at h3; omega
      | cons c l3 =>
        cases l4 with
        | nil => simp only [List.length_cons, List.length_nil] at h4; omega
        | cons d l4 =>
          simp only [List.length_cons, Nat.succ.injEq] at h2 h3 h4
          rw [trigDot_cons_eq]
          simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
                     List.getD_cons_succ]
          rw [ih (m + 1) l2 l3 l4 h2 h3 h4]
          have hcongr : ∑ k ∈ Finset.range l1.length,
              (((l1.getD k 0 : ℝ) - (l2.getD k 0 : ℝ)) * (((cosU ((m + 1 + k) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)) +
               ((l3.getD k 0 : ℝ) - (l4.getD k 0 : ℝ)) * (((sinU ((m + 1 + k) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ))) =
              ∑ k ∈ Finset.range l1.length,
              (((l1.getD k 0 : ℝ) - (l2.getD k 0 : ℝ)) * (((cosU ((m + (k + 1)) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)) +
               ((l3.getD k 0 : ℝ) - (l4.getD k 0 : ℝ)) * (((sinU ((m + (k + 1)) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ))) :=
            Finset.sum_congr rfl fun k _ => by rw [show m + 1 + k = m + (k + 1) by omega]
          rw [hcongr]
          have hS : (SC_val : ℝ) ≠ 0 := by norm_num [SC_val]
          rw [add_zero]
          push_cast
          field_simp; ring

private lemma listOf12_getD (f : ℕ → ℕ) (k : ℕ) (hk : k < 12) :
    (listOf12 f).getD k 0 = f k := by
  unfold listOf12
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

lemma trigDot_listOf12_real_raw (jOff : ℕ) (f1 f2 f3 f4 : ℕ → ℕ) :
    let res := trigDot jOff 1 (listOf12 f1) (listOf12 f2) (listOf12 f3) (listOf12 f4) 0 0
    ((res.1 : ℝ) - (res.2 : ℝ)) / (SC_val : ℝ) =
      ∑ k ∈ Finset.range 12,
        (((f1 k : ℝ) - (f2 k : ℝ)) * (((cosU ((k + 1) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ)) +
         ((f3 k : ℝ) - (f4 k : ℝ)) * (((sinU ((k + 1) * jOff) : ℝ) - (SC_val : ℝ)) / (SC_val : ℝ))) := by
  dsimp only
  have h := trigDot_eq_sum jOff 1 (listOf12 f1) (listOf12 f2) (listOf12 f3) (listOf12 f4)
    rfl rfl rfl 0 0
  rw [h, Nat.cast_zero, sub_self, zero_div, zero_add]
  have hlen : (listOf12 f1).length = 12 := rfl
  rw [hlen]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt : k < 12 := Finset.mem_range.mp hk
  rw [listOf12_getD f1 k hklt, listOf12_getD f2 k hklt,
      listOf12_getD f3 k hklt, listOf12_getD f4 k hklt,
      show 1 + k = k + 1 by omega]

private lemma jqLoop_eq_sum (a0p a0n a1p a1n a2p a2n eq_i : ℕ)
    (bps bns gps gns : List ℕ) (n j acc : ℕ) :
    jqLoop a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns n j acc =
      acc + ∑ r ∈ Finset.range n, jqNode a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns (j + r) := by
  induction n generalizing j acc with
  | zero =>
    have h0 : jqLoop a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns 0 j acc = acc := rfl
    rw [h0]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ m ih =>
    rw [jqLoop_succ_eq, ih]
    simp only [Finset.sum_range_succ', Nat.add_zero]
    have hcongr : ∑ r ∈ Finset.range m, jqNode a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns (j + 1 + r) =
        ∑ r ∈ Finset.range m, jqNode a0p a0n a1p a1n a2p a2n eq_i bps bns gps gns (j + (r + 1)) :=
      Finset.sum_congr rfl fun r _ => by congr 1; omega
    rw [hcongr]; omega

private lemma jpLoop_eq_sum (l0p l0n lzp lzn ep_i : ℕ)
    (ups uns vps vns : List ℕ) (n j acc : ℕ) :
    jpLoop l0p l0n lzp lzn ep_i ups uns vps vns n j acc =
      acc + ∑ r ∈ Finset.range n, jpNode l0p l0n lzp lzn ep_i ups uns vps vns (j + r) := by
  induction n generalizing j acc with
  | zero =>
    have h0 : jpLoop l0p l0n lzp lzn ep_i ups uns vps vns 0 j acc = acc := rfl
    rw [h0]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ m ih =>
    rw [jpLoop_succ_eq, ih]
    simp only [Finset.sum_range_succ', Nat.add_zero]
    have hcongr : ∑ r ∈ Finset.range m, jpNode l0p l0n lzp lzn ep_i ups uns vps vns (j + 1 + r) =
        ∑ r ∈ Finset.range m, jpNode l0p l0n lzp lzn ep_i ups uns vps vns (j + (r + 1)) :=
      Finset.sum_congr rfl fun r _ => by congr 1; omega
    rw [hcongr]; omega

private lemma list_sum_eq_sum_getD (l : List ℕ) :
    l.sum = ∑ c ∈ Finset.range l.length, l.getD c 0 := by
  induction l with
  | nil => simp only [List.sum_nil, List.length_nil, Finset.range_zero, Finset.sum_empty]
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
               List.getD_cons_succ, ih]
    omega

lemma qChunks_sum_eq (B : BoxCert) (hB : BoxVerified B) :
    B.qChunks.sum = ∑ j ∈ Finset.range (4 * G_val + 1),
      jqNode B.a0p B.a0n B.a1p B.a1n B.a2p B.a2n B.eq_i
        (listOf12 (fun k => (betaPN B k).1))
        (listOf12 (fun k => (betaPN B k).2))
        (listOf12 (fun k => B.gp.getD k 0))
        (listOf12 (fun k => B.gn.getD k 0)) j := by
  set f := jqNode B.a0p B.a0n B.a1p B.a1n B.a2p B.a2n B.eq_i
    (listOf12 (fun k => (betaPN B k).1))
    (listOf12 (fun k => (betaPN B k).2))
    (listOf12 (fun k => B.gp.getD k 0))
    (listOf12 (fun k => B.gn.getD k 0))
  have hc : ∀ c < 7, B.qChunks.getD c 0 =
      ∑ r ∈ Finset.range (min 100 (601 - c * 100)), f (c * 100 + r) := by
    intro c hc7
    have hchk := hB.qchunk_ok c hc7
    unfold checkOneQChunk at hchk
    have heq : jqLoop B.a0p B.a0n B.a1p B.a1n B.a2p B.a2n B.eq_i
        (listOf12 (fun k => (betaPN B k).1))
        (listOf12 (fun k => (betaPN B k).2))
        (listOf12 (fun k => B.gp.getD k 0))
        (listOf12 (fun k => B.gn.getD k 0))
        (match Nat.ble CHUNK_val ((4 * G_val + 1) - c * CHUNK_val) with
          | true => CHUNK_val | false => (4 * G_val + 1) - c * CHUNK_val)
        (c * CHUNK_val) 0 = B.qChunks.getD c 0 := Nat.eq_of_beq_eq_true hchk
    rw [jqLoop_eq_sum, zero_add] at heq
    rw [← heq]
    have hlen : (match Nat.ble CHUNK_val ((4 * G_val + 1) - c * CHUNK_val) with
        | true => CHUNK_val | false => (4 * G_val + 1) - c * CHUNK_val) =
        min 100 (601 - c * 100) := by
      rcases c with _ | _ | _ | _ | _ | _ | _ | c
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [hlen]; rfl
  rw [list_sum_eq_sum_getD, hB.qlen]
  have h7 : ∑ c ∈ Finset.range 7, B.qChunks.getD c 0 =
      B.qChunks.getD 0 0 + B.qChunks.getD 1 0 + B.qChunks.getD 2 0 +
      B.qChunks.getD 3 0 + B.qChunks.getD 4 0 + B.qChunks.getD 5 0 + B.qChunks.getD 6 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h7, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
      hc 4 (by omega), hc 5 (by omega), hc 6 (by omega)]
  have h601 : 4 * G_val + 1 = 601 := rfl
  rw [h601]
  have hsplit : ∀ a b : ℕ, ∑ j ∈ Finset.range (a + b), f j =
      (∑ j ∈ Finset.range a, f j) + ∑ r ∈ Finset.range b, f (a + r) :=
    fun a b => Finset.sum_range_add f a b
  have hs6 : ∑ j ∈ Finset.range 601, f j = (∑ j ∈ Finset.range 600, f j) + ∑ r ∈ Finset.range 1, f (600 + r) := hsplit 600 1
  have hs5 : ∑ j ∈ Finset.range 600, f j = (∑ j ∈ Finset.range 500, f j) + ∑ r ∈ Finset.range 100, f (500 + r) := hsplit 500 100
  have hs4 : ∑ j ∈ Finset.range 500, f j = (∑ j ∈ Finset.range 400, f j) + ∑ r ∈ Finset.range 100, f (400 + r) := hsplit 400 100
  have hs3 : ∑ j ∈ Finset.range 400, f j = (∑ j ∈ Finset.range 300, f j) + ∑ r ∈ Finset.range 100, f (300 + r) := hsplit 300 100
  have hs2 : ∑ j ∈ Finset.range 300, f j = (∑ j ∈ Finset.range 200, f j) + ∑ r ∈ Finset.range 100, f (200 + r) := hsplit 200 100
  have hs1 : ∑ j ∈ Finset.range 200, f j = (∑ j ∈ Finset.range 100, f j) + ∑ r ∈ Finset.range 100, f (100 + r) := hsplit 100 100
  simp only [Nat.reduceMul, Nat.reduceSub, zero_add] at *
  norm_num at *
  omega

lemma pChunks_sum_eq (B : BoxCert) (hB : BoxVerified B) :
    B.pChunks.sum = ∑ j ∈ Finset.range (2 * G_val + 1),
      jpNode B.l0p B.l0n (lamzPN B).1 (lamzPN B).2 B.ep_i
        (listOf12 (fun k => (uPN B k).1))
        (listOf12 (fun k => (uPN B k).2))
        (listOf12 (fun k => (vPN B k).1))
        (listOf12 (fun k => (vPN B k).2)) j := by
  set f := jpNode B.l0p B.l0n (lamzPN B).1 (lamzPN B).2 B.ep_i
    (listOf12 (fun k => (uPN B k).1))
    (listOf12 (fun k => (uPN B k).2))
    (listOf12 (fun k => (vPN B k).1))
    (listOf12 (fun k => (vPN B k).2))
  have hc : ∀ c < 4, B.pChunks.getD c 0 =
      ∑ r ∈ Finset.range (min 100 (301 - c * 100)), f (c * 100 + r) := by
    intro c hc4
    have hchk := hB.pchunk_ok c hc4
    unfold checkOnePChunk at hchk
    have heq : jpLoop B.l0p B.l0n (lamzPN B).1 (lamzPN B).2 B.ep_i
        (listOf12 (fun k => (uPN B k).1))
        (listOf12 (fun k => (uPN B k).2))
        (listOf12 (fun k => (vPN B k).1))
        (listOf12 (fun k => (vPN B k).2))
        (match Nat.ble CHUNK_val ((2 * G_val + 1) - c * CHUNK_val) with
          | true => CHUNK_val | false => (2 * G_val + 1) - c * CHUNK_val)
        (c * CHUNK_val) 0 = B.pChunks.getD c 0 := Nat.eq_of_beq_eq_true hchk
    rw [jpLoop_eq_sum, zero_add] at heq
    rw [← heq]
    have hlen : (match Nat.ble CHUNK_val ((2 * G_val + 1) - c * CHUNK_val) with
        | true => CHUNK_val | false => (2 * G_val + 1) - c * CHUNK_val) =
        min 100 (301 - c * 100) := by
      rcases c with _ | _ | _ | _ | c
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    rw [hlen]; rfl
  rw [list_sum_eq_sum_getD, hB.plen]
  have h4 : ∑ c ∈ Finset.range 4, B.pChunks.getD c 0 =
      B.pChunks.getD 0 0 + B.pChunks.getD 1 0 + B.pChunks.getD 2 0 + B.pChunks.getD 3 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [h4, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
  have h301 : 2 * G_val + 1 = 301 := rfl
  rw [h301]
  have hsplit : ∀ a b : ℕ, ∑ j ∈ Finset.range (a + b), f j =
      (∑ j ∈ Finset.range a, f j) + ∑ r ∈ Finset.range b, f (a + r) :=
    fun a b => Finset.sum_range_add f a b
  have hs3 : ∑ j ∈ Finset.range 301, f j = (∑ j ∈ Finset.range 300, f j) + ∑ r ∈ Finset.range 1, f (300 + r) := hsplit 300 1
  have hs2 : ∑ j ∈ Finset.range 300, f j = (∑ j ∈ Finset.range 200, f j) + ∑ r ∈ Finset.range 100, f (200 + r) := hsplit 200 100
  have hs1 : ∑ j ∈ Finset.range 200, f j = (∑ j ∈ Finset.range 100, f j) + ∑ r ∈ Finset.range 100, f (100 + r) := hsplit 100 100
  simp only [Nat.reduceMul, Nat.reduceSub, zero_add] at *
  norm_num at *
  omega

end Erdos36
