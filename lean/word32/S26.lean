import Defs
namespace Tangram
theorem s_26_0 : slice W 26 0 = true := by decide +kernel
theorem s_26_1 : slice W 26 1 = true := by decide +kernel
theorem s_26_2 : slice W 26 2 = true := by decide +kernel
theorem s_26_3 : slice W 26 3 = true := by decide +kernel
theorem s_26_4 : slice W 26 4 = true := by decide +kernel
theorem s_26_5 : slice W 26 5 = true := by decide +kernel
theorem s_26_6 : slice W 26 6 = true := by decide +kernel
theorem c_26 : checkAt W 26 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 6 := hj
  match j, hj with
  | 0, _ => exact s_26_0
  | 1, _ => exact s_26_1
  | 2, _ => exact s_26_2
  | 3, _ => exact s_26_3
  | 4, _ => exact s_26_4
  | 5, _ => exact s_26_5
  | 6, _ => exact s_26_6
  | n+7, h => omega
end Tangram
