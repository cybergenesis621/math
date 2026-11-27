import GodelAscension.CoreKernel
import GodelAscension.TuranK43Kernel
import GodelAscension.TuranK43_N5_19over32_B0

namespace GodelAscension.TuranK43_N5_19over32
open GodelAscension.CoreKernel
open GodelAscension.TuranK43Kernel

def certObj : Fin 23 → Int :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val = 1 then 240000000000000 else (0 : Int)) else 360000000000000) else (if g.val < 5 then (if g.val < 4 then 600000000000000 else 480000000000000) else 480000000000000)) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then 600000000000000 else 720000000000000) else 840000000000000) else (if g.val < 11 then (if g.val < 10 then 120000000000000 else 360000000000000) else 480000000000000))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then 720000000000000 else 240000000000000) else 360000000000000) else (if g.val < 17 then (if g.val < 16 then 480000000000000 else 600000000000000) else 720000000000000)) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then 360000000000000 else 600000000000000) else 480000000000000) else (if g.val < 22 then 600000000000000 else 720000000000000))))

def certEdgeCounts : Fin 23 → Nat :=
  fun g => (if g.val < 12 then (if g.val < 6 then (if g.val < 3 then (if g.val < 2 then (if g.val = 1 then 2 else (0 : Nat)) else 3) else (if g.val < 5 then (if g.val < 4 then 5 else 4) else 4)) else (if g.val < 9 then (if g.val < 8 then (if g.val < 7 then 5 else 6) else 7) else (if g.val < 11 then (if g.val < 10 then 1 else 3) else 4))) else (if g.val < 18 then (if g.val < 15 then (if g.val < 14 then (if g.val < 13 then 6 else 2) else 3) else (if g.val < 17 then (if g.val < 16 then 4 else 5) else 6)) else (if g.val < 21 then (if g.val < 20 then (if g.val < 19 then 3 else 5) else 4) else (if g.val < 22 then 5 else 6))))

def certObjScaleEqOk (g : Fin 23) : Prop :=
  certObj g = ((120000000000000 * certEdgeCounts g : Nat) : Int)

instance certObjScaleEqOk_dec (g : Fin 23) : Decidable (certObjScaleEqOk g) :=
  inferInstanceAs (Decidable (_ = _))

def certBlocks : List (LdltMatBlock 23) := [block_0, block_1, block_2, block_3, block_4]

theorem certBlocks_D_nonneg : ∀ b ∈ certBlocks, ∀ k : Fin b.rank, 0 ≤ b.D k := by
  intro b hb
  simp only [certBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact block_0_D_nonneg
  · exact block_1_D_nonneg
  · exact block_2_D_nonneg
  · exact block_3_D_nonneg
  · exact block_4_D_nonneg

def fastTotalTrace (g : Fin 23) : Int :=
  (fastTrace_0 g + (fastTrace_1 g + (fastTrace_2 g + (fastTrace_3 g + (fastTrace_4 g + 0)))))

theorem sumMatBlockTrace_eq (g : Fin 23) : sumMatBlockTrace certBlocks g = fastTotalTrace g := by
  simp only [certBlocks, sumMatBlockTrace, fastTotalTrace, block_0_trace_eq, block_1_trace_eq, block_2_trace_eq, block_3_trace_eq, block_4_trace_eq]

def slackOk (x : Fin 23) : Prop :=
  fastTotalTrace x ≤ 19 * 37500000000000 - certObj x

instance slackOk_dec (x : Fin 23) : Decidable (slackOk x) :=
  inferInstanceAs (Decidable (_ ≤ _))

end GodelAscension.TuranK43_N5_19over32
