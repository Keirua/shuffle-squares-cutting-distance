import Defs
namespace Tangram
theorem s_30_0 : slice W 30 0 = true := by decide +kernel
theorem s_30_1 : slice W 30 1 = true := by decide +kernel
theorem s_30_2 : slice W 30 2 = true := by decide +kernel
theorem c_30 : checkAt W 30 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 2 := hj
  match j, hj with
  | 0, _ => exact s_30_0
  | 1, _ => exact s_30_1
  | 2, _ => exact s_30_2
  | n+3, h => omega
end Tangram
