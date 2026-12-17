import Defs
namespace Tangram
theorem s_28_0 : slice W 28 0 = true := by decide +kernel
theorem s_28_1 : slice W 28 1 = true := by decide +kernel
theorem s_28_2 : slice W 28 2 = true := by decide +kernel
theorem s_28_3 : slice W 28 3 = true := by decide +kernel
theorem s_28_4 : slice W 28 4 = true := by decide +kernel
theorem c_28 : checkAt W 28 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 4 := hj
  match j, hj with
  | 0, _ => exact s_28_0
  | 1, _ => exact s_28_1
  | 2, _ => exact s_28_2
  | 3, _ => exact s_28_3
  | 4, _ => exact s_28_4
  | n+5, h => omega
end Tangram
