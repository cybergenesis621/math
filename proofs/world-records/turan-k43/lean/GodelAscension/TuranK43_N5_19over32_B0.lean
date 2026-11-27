import GodelAscension.CoreKernel
import GodelAscension.TuranK43Kernel

namespace GodelAscension.TuranK43_N5_19over32
open GodelAscension.CoreKernel
open GodelAscension.TuranK43Kernel

set_option maxHeartbeats 2000000 in
def entries_0 : Fin 23 → List SE :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val < 1 then [SE.mk 0 0 30] else [SE.mk 0 0 20, SE.mk 0 1 4, SE.mk 1 1 2]) else [SE.mk 0 0 16, SE.mk 0 1 5, SE.mk 1 1 4]) else (if g.val < 5 then (if g.val < 4 then [SE.mk 0 0 10, SE.mk 0 1 5, SE.mk 1 1 10] else [SE.mk 0 0 12, SE.mk 0 1 6, SE.mk 1 1 6]) else [SE.mk 0 0 10, SE.mk 0 1 8, SE.mk 1 1 4])) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then [SE.mk 0 0 8, SE.mk 0 1 7, SE.mk 1 1 8] else [SE.mk 0 0 6, SE.mk 0 1 6, SE.mk 1 1 12]) else [SE.mk 0 0 4, SE.mk 0 1 5, SE.mk 1 1 16]) else (if g.val < 11 then (if g.val < 10 then [SE.mk 0 0 24, SE.mk 0 1 3] else [SE.mk 0 0 14, SE.mk 0 1 7, SE.mk 1 1 2]) else [SE.mk 0 0 10, SE.mk 0 1 8, SE.mk 1 1 4]))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then [SE.mk 0 0 6, SE.mk 0 1 6, SE.mk 1 1 12] else [SE.mk 0 0 18, SE.mk 0 1 6]) else [SE.mk 0 0 12, SE.mk 0 1 9]) else (if g.val < 17 then (if g.val < 16 then [SE.mk 0 0 12, SE.mk 0 1 6, SE.mk 1 1 6] else [SE.mk 0 0 6, SE.mk 0 1 9, SE.mk 1 1 6]) else [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 1 1 10])) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then [SE.mk 0 0 12, SE.mk 0 1 9] else [SE.mk 0 0 8, SE.mk 0 1 7, SE.mk 1 1 8]) else [SE.mk 0 0 8, SE.mk 0 1 10, SE.mk 1 1 2]) else (if g.val < 22 then [SE.mk 0 0 4, SE.mk 0 1 11, SE.mk 1 1 4] else [SE.mk 0 1 12, SE.mk 1 1 6]))))

set_option maxHeartbeats 2000000 in
def block_0 : LdltMatBlock 23 where
  dim  := 2
  rank := 2
  D    := fun k => (if k.val < 1 then 256 else 400000000)
  L    := fun i k => (if i.val < 1 then (if k.val = 0 then 1250 else (0 : Int)) else (if k.val < 1 then (-927) else 1))
  A    := fun g i j => sparseSymAt (entries_0 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_0_D_nonneg : ∀ k : Fin 2, 0 ≤ block_0.D k := by
  have h : allFin 2 (fun k => decide (0 ≤ block_0.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

set_option maxHeartbeats 2000000 in
def Qlo_0 : Fin 2 → Fin 2 → Int :=
  fun i j => (if i.val < 1 then (if j.val = 0 then 400000000 else (0 : Int)) else (if j.val < 1 then (-296640000) else 619988224))

def Qmat_0 (i j : Fin 2) : Int :=
  if j.val ≤ i.val then Qlo_0 i j else Qlo_0 j i

theorem block_0_Q_symm (i j : Fin 2) : Qmat_0 i j = Qmat_0 j i := by
  unfold Qmat_0
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_0_QrowOk (r : Fin 2) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_0_QrowOk_dec (r : Fin 2) : Decidable (block_0_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_0_Qchk_0 :
    checkRange block_0_QrowOk 0 2 (by omega) = true := by
  decide

theorem block_0_Qrow_all (r : Fin 2) : block_0_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_0_QrowOk 0 2 (by omega) block_0_Qchk_0 r (by omega) (by omega)

theorem block_0_Q_eq_lo (i j : Fin 2) (hji : j.val ≤ i.val) : matBlockQ block_0 i j = Qlo_0 i j := by
  have hr := block_0_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 2) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_0_Q_eq (i j : Fin 2) : matBlockQ block_0 i j = Qmat_0 i j := by
  unfold Qmat_0
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_0_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_0 i j]
    exact block_0_Q_eq_lo j i (by omega)

def fastTrace_0 (g : Fin 23) : Int :=
  sparseSymDot 2 Qmat_0 (entries_0 g)

theorem block_0_trace_eq (g : Fin 23) : matBlockTrace block_0 g = fastTrace_0 g := by
  unfold matBlockTrace fastTrace_0
  have hq : sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) =
            sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => Qmat_0 i j * sparseSymAt (entries_0 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_0_Q_eq i j]
  change sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_0 block_0_Q_symm (entries_0 g)

set_option maxHeartbeats 2000000 in
def entries_1 : Fin 23 → List SE :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val < 1 then [SE.mk 0 0 120] else [SE.mk 0 1 8, SE.mk 0 4 16, SE.mk 1 4 16, SE.mk 4 4 16]) else [SE.mk 1 1 4, SE.mk 1 2 4, SE.mk 1 4 16, SE.mk 4 4 24, SE.mk 4 5 8]) else (if g.val < 5 then (if g.val < 4 then [SE.mk 2 5 20, SE.mk 5 5 20] else [SE.mk 1 2 4, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 5 5 4]) else [SE.mk 0 2 8, SE.mk 0 5 16, SE.mk 2 2 8, SE.mk 5 5 16])) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then [SE.mk 1 2 2, SE.mk 1 5 4, SE.mk 2 2 4, SE.mk 2 3 2, SE.mk 2 4 4, SE.mk 3 5 4, SE.mk 4 5 8, SE.mk 5 5 8] else [SE.mk 2 2 12, SE.mk 3 3 12, SE.mk 5 5 24]) else [SE.mk 2 3 4, SE.mk 3 3 12, SE.mk 3 5 8]) else (if g.val < 11 then (if g.val < 10 then [SE.mk 0 0 36, SE.mk 0 1 12, SE.mk 0 4 24] else [SE.mk 0 1 4, SE.mk 0 2 4, SE.mk 0 4 8, SE.mk 0 5 8, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 4 4 4, SE.mk 4 5 4]) else [SE.mk 1 1 4, SE.mk 1 3 2, SE.mk 1 4 8, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 3 4 4, SE.mk 4 4 16, SE.mk 4 5 4]))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then [SE.mk 2 3 4, SE.mk 2 5 8, SE.mk 3 5 8, SE.mk 5 5 8] else [SE.mk 0 0 12, SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 0 4 16, SE.mk 0 5 8, SE.mk 1 1 4, SE.mk 4 4 8]) else [SE.mk 0 0 12, SE.mk 0 2 12, SE.mk 0 5 24]) else (if g.val < 17 then (if g.val < 16 then [SE.mk 1 2 12, SE.mk 4 5 24] else [SE.mk 1 3 4, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 3 4 8, SE.mk 4 4 4, SE.mk 4 5 4]) else [SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 2 3 2, SE.mk 3 4 8, SE.mk 3 5 4, SE.mk 4 5 4])) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then [SE.mk 0 1 6, SE.mk 0 3 6, SE.mk 0 4 12, SE.mk 1 1 12, SE.mk 4 4 24] else [SE.mk 1 2 4, SE.mk 1 3 2, SE.mk 2 5 8, SE.mk 3 4 4, SE.mk 4 5 8, SE.mk 5 5 8]) else [SE.mk 0 1 2, SE.mk 0 2 4, SE.mk 0 3 6, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 4 5 4]) else (if g.val < 22 then [SE.mk 0 2 4, SE.mk 0 3 12, SE.mk 0 5 8, SE.mk 2 2 4, SE.mk 5 5 8] else [SE.mk 0 3 24]))))

set_option maxHeartbeats 2000000 in
def block_1 : LdltMatBlock 23 where
  dim  := 6
  rank := 5
  D    := fun k => (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then 94739 else 316524) else 35104) else (if k.val < 4 then 1 else 4))
  L    := fun i k => (if i.val < 3 then (if i.val < 2 then (if i.val < 1 then (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then (-5726) else 2423) else 4671) else (if k.val < 4 then (-8603) else (-1359))) else (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then 1117 else 5000) else (0 : Int)) else (0 : Int))) else (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then (-4835) else (-3190)) else (-2292)) else (if k.val < 4 then 4527 else 5000))) else (if i.val < 5 then (if i.val < 4 then (if k.val = 0 then 10000 else (0 : Int)) else (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then 1473 else 2687) else 10000) else (0 : Int))) else (if k.val < 3 then (if k.val < 2 then (if k.val < 1 then (-4978) else (-2264)) else (-6294)) else (if k.val = 3 then 10000 else (0 : Int)))))
  A    := fun g i j => sparseSymAt (entries_1 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_1_D_nonneg : ∀ k : Fin 5, 0 ≤ block_1.D k := by
  have h : allFin 5 (fun k => decide (0 ≤ block_1.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

set_option maxHeartbeats 2000000 in
def Qlo_1 : Fin 6 → Fin 6 → Int :=
  fun i j => (if i.val < 3 then (if i.val < 2 then (if i.val < 1 then (if j.val = 0 then 5730493655157 else (0 : Int)) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then 3228743110862 else 8031304808171) else (0 : Int)) else (0 : Int))) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then (-199549162399) else (-5560214243605)) else 5620245868860) else (0 : Int))) else (if i.val < 5 then (if i.val < 4 then (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then (-5424755140000) else 1058234630000) else (-4580630650000)) else (if j.val = 3 then 9473900000000 else (0 : Int))) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then 2901402878802 else 4408377900999) else (-4192405536465)) else (if j.val < 5 then (if j.val < 4 then 1395505470000 else 6001251423487) else (0 : Int)))) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then (-68021879932) else (-4109840878814)) else 5072675147602) else (if j.val < 5 then (if j.val < 4 then (-4716107420000) else (-4829660355798)) else 5360809235724))))

def Qmat_1 (i j : Fin 6) : Int :=
  if j.val ≤ i.val then Qlo_1 i j else Qlo_1 j i

theorem block_1_Q_symm (i j : Fin 6) : Qmat_1 i j = Qmat_1 j i := by
  unfold Qmat_1
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_1_QrowOk (r : Fin 6) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_1_QrowOk_dec (r : Fin 6) : Decidable (block_1_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_1_Qchk_0 :
    checkRange block_1_QrowOk 0 6 (by omega) = true := by
  decide

theorem block_1_Qrow_all (r : Fin 6) : block_1_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_1_QrowOk 0 6 (by omega) block_1_Qchk_0 r (by omega) (by omega)

theorem block_1_Q_eq_lo (i j : Fin 6) (hji : j.val ≤ i.val) : matBlockQ block_1 i j = Qlo_1 i j := by
  have hr := block_1_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 6) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_1_Q_eq (i j : Fin 6) : matBlockQ block_1 i j = Qmat_1 i j := by
  unfold Qmat_1
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_1_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_1 i j]
    exact block_1_Q_eq_lo j i (by omega)

def fastTrace_1 (g : Fin 23) : Int :=
  sparseSymDot 6 Qmat_1 (entries_1 g)

theorem block_1_trace_eq (g : Fin 23) : matBlockTrace block_1 g = fastTrace_1 g := by
  unfold matBlockTrace fastTrace_1
  have hq : sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) =
            sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => Qmat_1 i j * sparseSymAt (entries_1 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_1_Q_eq i j]
  change sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_1 block_1_Q_symm (entries_1 g)

set_option maxHeartbeats 2000000 in
def entries_2 : Fin 23 → List SE :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val = 1 then [SE.mk 0 0 (-16)] else []) else [SE.mk 0 0 (-8), SE.mk 0 1 8]) else (if g.val < 5 then (if g.val < 4 then [SE.mk 1 1 (-20)] else [SE.mk 0 0 (-4), SE.mk 0 1 4, SE.mk 1 1 (-4)]) else [SE.mk 1 1 16])) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then [SE.mk 1 1 8] else [SE.mk 1 1 24]) else []) else (if g.val < 11 then (if g.val = 10 then [SE.mk 0 0 (-4), SE.mk 0 1 (-4)] else []) else [SE.mk 0 1 (-4)]))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then [SE.mk 1 1 (-8)] else [SE.mk 0 0 8]) else []) else (if g.val < 17 then (if g.val < 16 then [SE.mk 0 1 24] else [SE.mk 0 0 (-4), SE.mk 0 1 (-4)]) else [SE.mk 0 1 4])) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then [SE.mk 0 0 24] else [SE.mk 0 1 8, SE.mk 1 1 (-8)]) else [SE.mk 0 1 (-4)]) else (if g.val = 21 then [SE.mk 1 1 8] else []))))

set_option maxHeartbeats 2000000 in
def block_2 : LdltMatBlock 23 where
  dim  := 2
  rank := 2
  D    := fun k => (if k.val < 1 then 66132 else 100000000)
  L    := fun i k => (if i.val < 1 then (if k.val = 0 then 5000 else (0 : Int)) else (if k.val < 1 then (-2001) else 1))
  A    := fun g i j => sparseSymAt (entries_2 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_2_D_nonneg : ∀ k : Fin 2, 0 ≤ block_2.D k := by
  have h : allFin 2 (fun k => decide (0 ≤ block_2.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

set_option maxHeartbeats 2000000 in
def Qlo_2 : Fin 2 → Fin 2 → Int :=
  fun i j => (if i.val < 1 then (if j.val = 0 then 1653300000000 else (0 : Int)) else (if j.val < 1 then (-661650660000) else 264892594132))

def Qmat_2 (i j : Fin 2) : Int :=
  if j.val ≤ i.val then Qlo_2 i j else Qlo_2 j i

theorem block_2_Q_symm (i j : Fin 2) : Qmat_2 i j = Qmat_2 j i := by
  unfold Qmat_2
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_2_QrowOk (r : Fin 2) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_2_QrowOk_dec (r : Fin 2) : Decidable (block_2_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_2_Qchk_0 :
    checkRange block_2_QrowOk 0 2 (by omega) = true := by
  decide

theorem block_2_Qrow_all (r : Fin 2) : block_2_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_2_QrowOk 0 2 (by omega) block_2_Qchk_0 r (by omega) (by omega)

theorem block_2_Q_eq_lo (i j : Fin 2) (hji : j.val ≤ i.val) : matBlockQ block_2 i j = Qlo_2 i j := by
  have hr := block_2_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 2) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_2_Q_eq (i j : Fin 2) : matBlockQ block_2 i j = Qmat_2 i j := by
  unfold Qmat_2
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_2_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_2 i j]
    exact block_2_Q_eq_lo j i (by omega)

def fastTrace_2 (g : Fin 23) : Int :=
  sparseSymDot 2 Qmat_2 (entries_2 g)

theorem block_2_trace_eq (g : Fin 23) : matBlockTrace block_2 g = fastTrace_2 g := by
  unfold matBlockTrace fastTrace_2
  have hq : sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) =
            sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => Qmat_2 i j * sparseSymAt (entries_2 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_2_Q_eq i j]
  change sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_2 block_2_Q_symm (entries_2 g)

set_option maxHeartbeats 2000000 in
def entries_3 : Fin 23 → List SE :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val = 1 then [SE.mk 0 0 24] else []) else [SE.mk 0 0 12, SE.mk 0 1 4, SE.mk 0 3 8]) else (if g.val < 5 then (if g.val < 4 then [SE.mk 1 3 20, SE.mk 3 3 20] else [SE.mk 0 1 4, SE.mk 0 3 8, SE.mk 1 3 8, SE.mk 3 3 8]) else [SE.mk 1 3 16, SE.mk 3 3 16])) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then [SE.mk 0 2 2, SE.mk 0 4 4, SE.mk 1 2 4, SE.mk 1 3 8, SE.mk 3 3 8, SE.mk 3 4 8] else [SE.mk 1 2 12, SE.mk 3 4 24]) else [SE.mk 1 2 4, SE.mk 2 2 4, SE.mk 2 4 16, SE.mk 3 4 8, SE.mk 4 4 24]) else (if g.val < 11 then (if g.val < 10 then [SE.mk 0 0 12] else [SE.mk 0 1 4, SE.mk 0 3 8, SE.mk 1 3 4, SE.mk 3 3 4]) else [SE.mk 0 1 2, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 8, SE.mk 1 2 2, SE.mk 3 4 4]))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then [SE.mk 1 2 4, SE.mk 1 3 4, SE.mk 1 4 4, SE.mk 2 3 4, SE.mk 2 4 4, SE.mk 3 3 4, SE.mk 3 4 12, SE.mk 4 4 4] else [SE.mk 0 1 4, SE.mk 0 3 8]) else [SE.mk 1 1 12, SE.mk 3 3 24]) else (if g.val < 17 then (if g.val < 16 then [SE.mk 0 0 12, SE.mk 1 1 12, SE.mk 3 3 24] else [SE.mk 0 2 4, SE.mk 0 4 8, SE.mk 1 4 4, SE.mk 2 3 4, SE.mk 2 4 4, SE.mk 3 4 4, SE.mk 4 4 4]) else [SE.mk 0 2 2, SE.mk 0 4 4, SE.mk 1 4 4, SE.mk 2 2 4, SE.mk 2 3 4, SE.mk 2 4 8, SE.mk 3 4 4, SE.mk 4 4 16])) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then [SE.mk 0 2 6, SE.mk 0 4 12] else [SE.mk 0 1 2, SE.mk 0 3 4, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 4 4, SE.mk 2 3 4, SE.mk 3 3 8, SE.mk 3 4 8]) else [SE.mk 0 2 2, SE.mk 0 4 4, SE.mk 1 1 4, SE.mk 1 4 4, SE.mk 2 3 4, SE.mk 3 3 8, SE.mk 3 4 4]) else (if g.val < 22 then [SE.mk 1 4 8, SE.mk 2 2 4, SE.mk 2 3 8, SE.mk 3 4 8, SE.mk 4 4 8] else [SE.mk 2 2 24, SE.mk 4 4 48]))))

set_option maxHeartbeats 2000000 in
def block_3 : LdltMatBlock 23 where
  dim  := 5
  rank := 4
  D    := fun k => (if k.val < 2 then (if k.val < 1 then 74553 else 38306) else 1)
  L    := fun i k => (if i.val < 3 then (if i.val < 2 then (if i.val < 1 then (if k.val < 2 then (if k.val < 1 then (-592) else 10000) else (0 : Int)) else (if k.val = 0 then 10000 else (0 : Int))) else (if k.val < 2 then (if k.val < 1 then (-6529) else (-501)) else (if k.val < 3 then 3115 else 10000))) else (if i.val < 4 then (if k.val < 2 then (if k.val < 1 then (-4890) else (-1860)) else (if k.val = 2 then 10000 else (0 : Int))) else (if k.val < 2 then (if k.val < 1 then 3237 else 719) else (if k.val < 3 then (-3379) else (-4431)))))
  A    := fun g i j => sparseSymAt (entries_3 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_3_D_nonneg : ∀ k : Fin 4, 0 ≤ block_3.D k := by
  have h : allFin 4 (fun k => decide (0 ≤ block_3.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

set_option maxHeartbeats 2000000 in
def Qlo_3 : Fin 5 → Fin 5 → Int :=
  fun i j => (if i.val < 3 then (if i.val < 2 then (if i.val < 1 then (if j.val = 0 then 3856728142592 else (0 : Int)) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then (-441353760000) else 7455300000000) else (0 : Int)) else (0 : Int))) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then 96246809904 else (-4867565370000)) else 3187757977604) else (0 : Int))) else (if i.val < 4 then (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then (-496669611360) else (-3645641700000)) else 2415966445090) else (if j.val = 3 then 1915342228900 else (0 : Int))) else (if j.val < 3 then (if j.val < 2 then (if j.val < 1 then 132553927888 else 2413280610000) else (-1589484294868)) else (if j.val < 4 then (-1231356154330) else 801012692925))))

def Qmat_3 (i j : Fin 5) : Int :=
  if j.val ≤ i.val then Qlo_3 i j else Qlo_3 j i

theorem block_3_Q_symm (i j : Fin 5) : Qmat_3 i j = Qmat_3 j i := by
  unfold Qmat_3
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_3_QrowOk (r : Fin 5) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_3_QrowOk_dec (r : Fin 5) : Decidable (block_3_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_3_Qchk_0 :
    checkRange block_3_QrowOk 0 5 (by omega) = true := by
  decide

theorem block_3_Qrow_all (r : Fin 5) : block_3_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_3_QrowOk 0 5 (by omega) block_3_Qchk_0 r (by omega) (by omega)

theorem block_3_Q_eq_lo (i j : Fin 5) (hji : j.val ≤ i.val) : matBlockQ block_3 i j = Qlo_3 i j := by
  have hr := block_3_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 5) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_3_Q_eq (i j : Fin 5) : matBlockQ block_3 i j = Qmat_3 i j := by
  unfold Qmat_3
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_3_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_3 i j]
    exact block_3_Q_eq_lo j i (by omega)

def fastTrace_3 (g : Fin 23) : Int :=
  sparseSymDot 5 Qmat_3 (entries_3 g)

theorem block_3_trace_eq (g : Fin 23) : matBlockTrace block_3 g = fastTrace_3 g := by
  unfold matBlockTrace fastTrace_3
  have hq : sumInt (fun i : Fin 5 => sumInt (fun j : Fin 5 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) =
            sumInt (fun i : Fin 5 => sumInt (fun j : Fin 5 => Qmat_3 i j * sparseSymAt (entries_3 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_3_Q_eq i j]
  change sumInt (fun i : Fin 5 => sumInt (fun j : Fin 5 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_3 block_3_Q_symm (entries_3 g)

set_option maxHeartbeats 2000000 in
def entries_4 : Fin 23 → List SE :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then [] else (if g.val < 5 then (if g.val < 4 then [SE.mk 0 0 (-20)] else [SE.mk 0 0 (-8)]) else [SE.mk 0 0 (-16)])) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then [SE.mk 0 0 (-8), SE.mk 0 1 (-8)] else [SE.mk 0 1 (-24)]) else [SE.mk 0 1 (-8), SE.mk 1 1 (-8)]) else (if g.val < 11 then (if g.val = 10 then [SE.mk 0 0 (-4)] else []) else [SE.mk 0 1 (-4)]))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val = 12 then [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 1 1 (-4)] else []) else [SE.mk 0 0 24]) else (if g.val < 17 then (if g.val < 16 then [SE.mk 0 0 24] else [SE.mk 0 1 4, SE.mk 1 1 (-4)]) else [SE.mk 0 1 4])) else (if g.val < 21 then (if g.val < 20 then (if g.val = 19 then [SE.mk 0 0 8] else []) else [SE.mk 0 0 8, SE.mk 0 1 4]) else (if g.val < 22 then [SE.mk 0 1 8, SE.mk 1 1 8] else [SE.mk 1 1 48]))))

set_option maxHeartbeats 2000000 in
def block_4 : LdltMatBlock 23 where
  dim  := 2
  rank := 2
  D    := fun k => (if k.val < 1 then 54802 else 100000000)
  L    := fun i k => (if i.val < 1 then (if k.val = 0 then 10000 else (0 : Int)) else (if k.val < 1 then 6559 else 1))
  A    := fun g i j => sparseSymAt (entries_4 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_4_D_nonneg : ∀ k : Fin 2, 0 ≤ block_4.D k := by
  have h : allFin 2 (fun k => decide (0 ≤ block_4.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

set_option maxHeartbeats 2000000 in
def Qlo_4 : Fin 2 → Fin 2 → Int :=
  fun i j => (if i.val < 1 then (if j.val = 0 then 5480200000000 else (0 : Int)) else (if j.val < 1 then 3594463180000 else 2357708399762))

def Qmat_4 (i j : Fin 2) : Int :=
  if j.val ≤ i.val then Qlo_4 i j else Qlo_4 j i

theorem block_4_Q_symm (i j : Fin 2) : Qmat_4 i j = Qmat_4 j i := by
  unfold Qmat_4
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_4_QrowOk (r : Fin 2) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_4 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_4 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_4_QrowOk_dec (r : Fin 2) : Decidable (block_4_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_4_Qchk_0 :
    checkRange block_4_QrowOk 0 2 (by omega) = true := by
  decide

theorem block_4_Qrow_all (r : Fin 2) : block_4_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_4_QrowOk 0 2 (by omega) block_4_Qchk_0 r (by omega) (by omega)

theorem block_4_Q_eq_lo (i j : Fin 2) (hji : j.val ≤ i.val) : matBlockQ block_4 i j = Qlo_4 i j := by
  have hr := block_4_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 2) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_4_Q_eq (i j : Fin 2) : matBlockQ block_4 i j = Qmat_4 i j := by
  unfold Qmat_4
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_4_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_4 i j]
    exact block_4_Q_eq_lo j i (by omega)

def fastTrace_4 (g : Fin 23) : Int :=
  sparseSymDot 2 Qmat_4 (entries_4 g)

theorem block_4_trace_eq (g : Fin 23) : matBlockTrace block_4 g = fastTrace_4 g := by
  unfold matBlockTrace fastTrace_4
  have hq : sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) =
            sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => Qmat_4 i j * sparseSymAt (entries_4 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_4_Q_eq i j]
  change sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_4 block_4_Q_symm (entries_4 g)

end GodelAscension.TuranK43_N5_19over32
