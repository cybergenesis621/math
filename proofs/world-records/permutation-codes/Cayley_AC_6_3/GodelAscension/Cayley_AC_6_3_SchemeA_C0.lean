import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base

namespace GodelAscension.Cayley_AC_6_3_SchemeA_C0

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p1_s0 : checkCent3K1Slice ⟨1, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p1_s1 : checkCent3K1Slice ⟨1, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p1_s2 : checkCent3K1Slice ⟨1, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p1_s3 : checkCent3K1Slice ⟨1, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p2_s0 : checkCent3K2Slice ⟨1, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p2_s1 : checkCent3K2Slice ⟨1, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p2_s2 : checkCent3K2Slice ⟨1, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k1_p2_s3 : checkCent3K2Slice ⟨1, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k1 : checkCent3K ⟨1, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k1_p1_s0 cent3_k1_p1_s1 cent3_k1_p1_s2 cent3_k1_p1_s3, allFinFast_720_of_slices4 cent3_k1_p2_s0 cent3_k1_p2_s1 cent3_k1_p2_s2 cent3_k1_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p1_s0 : checkCent3K1Slice ⟨2, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p1_s1 : checkCent3K1Slice ⟨2, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p1_s2 : checkCent3K1Slice ⟨2, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p1_s3 : checkCent3K1Slice ⟨2, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p2_s0 : checkCent3K2Slice ⟨2, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p2_s1 : checkCent3K2Slice ⟨2, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p2_s2 : checkCent3K2Slice ⟨2, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k2_p2_s3 : checkCent3K2Slice ⟨2, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k2 : checkCent3K ⟨2, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k2_p1_s0 cent3_k2_p1_s1 cent3_k2_p1_s2 cent3_k2_p1_s3, allFinFast_720_of_slices4 cent3_k2_p2_s0 cent3_k2_p2_s1 cent3_k2_p2_s2 cent3_k2_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p1_s0 : checkCent3K1Slice ⟨3, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p1_s1 : checkCent3K1Slice ⟨3, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p1_s2 : checkCent3K1Slice ⟨3, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p1_s3 : checkCent3K1Slice ⟨3, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p2_s0 : checkCent3K2Slice ⟨3, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p2_s1 : checkCent3K2Slice ⟨3, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p2_s2 : checkCent3K2Slice ⟨3, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k3_p2_s3 : checkCent3K2Slice ⟨3, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k3 : checkCent3K ⟨3, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k3_p1_s0 cent3_k3_p1_s1 cent3_k3_p1_s2 cent3_k3_p1_s3, allFinFast_720_of_slices4 cent3_k3_p2_s0 cent3_k3_p2_s1 cent3_k3_p2_s2 cent3_k3_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p1_s0 : checkCent3K1Slice ⟨4, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p1_s1 : checkCent3K1Slice ⟨4, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p1_s2 : checkCent3K1Slice ⟨4, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p1_s3 : checkCent3K1Slice ⟨4, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p2_s0 : checkCent3K2Slice ⟨4, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p2_s1 : checkCent3K2Slice ⟨4, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p2_s2 : checkCent3K2Slice ⟨4, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k4_p2_s3 : checkCent3K2Slice ⟨4, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k4 : checkCent3K ⟨4, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k4_p1_s0 cent3_k4_p1_s1 cent3_k4_p1_s2 cent3_k4_p1_s3, allFinFast_720_of_slices4 cent3_k4_p2_s0 cent3_k4_p2_s1 cent3_k4_p2_s2 cent3_k4_p2_s3⟩

end GodelAscension.Cayley_AC_6_3_SchemeA_C0
