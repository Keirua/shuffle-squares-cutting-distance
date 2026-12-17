import Defs
namespace Tangram
theorem s_22_0 : slice W 22 0 = true := by decide +kernel
theorem s_22_1 : slice W 22 1 = true := by decide +kernel
theorem s_22_2 : slice W 22 2 = true := by decide +kernel
theorem s_22_3 : slice W 22 3 = true := by decide +kernel
theorem s_22_4 : slice W 22 4 = true := by decide +kernel
theorem s_22_5 : slice W 22 5 = true := by decide +kernel
theorem s_22_6 : slice W 22 6 = true := by decide +kernel
theorem s_22_7 : slice W 22 7 = true := by decide +kernel
theorem s_22_8 : slice W 22 8 = true := by decide +kernel
theorem s_22_9 : slice W 22 9 = true := by decide +kernel
theorem s_22_10 : slice W 22 10 = true := by decide +kernel
theorem c_22 : checkAt W 22 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 10 := hj
  match j, hj with
  | 0, _ => exact s_22_0
  | 1, _ => exact s_22_1
  | 2, _ => exact s_22_2
  | 3, _ => exact s_22_3
  | 4, _ => exact s_22_4
  | 5, _ => exact s_22_5
  | 6, _ => exact s_22_6
  | 7, _ => exact s_22_7
  | 8, _ => exact s_22_8
  | 9, _ => exact s_22_9
  | 10, _ => exact s_22_10
  | n+11, h => omega
end Tangram
