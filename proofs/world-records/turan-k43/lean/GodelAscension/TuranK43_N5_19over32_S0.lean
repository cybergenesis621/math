import GodelAscension.TuranK43_N5_19over32_Base

namespace GodelAscension.TuranK43_N5_19over32
open GodelAscension.CoreKernel
open GodelAscension.TuranK43Kernel

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_0 :
    checkRange slackOk 0 23 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem edge_scale_chk_0 :
    checkRange certObjScaleEqOk 0 23 (by omega) = true := by
  decide

end GodelAscension.TuranK43_N5_19over32
