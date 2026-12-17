import Defs
namespace Tangram
theorem s_23_0 : slice W 23 0 = true := by decide +kernel
theorem s_23_1 : slice W 23 1 = true := by decide +kernel
theorem s_23_2 : slice W 23 2 = true := by decide +kernel
theorem s_23_3 : slice W 23 3 = true := by decide +kernel
theorem s_23_4 : slice W 23 4 = true := by decide +kernel
theorem s_23_5 : slice W 23 5 = true := by decide +kernel
theorem s_23_6 : slice W 23 6 = true := by decide +kernel
theorem s_23_7 : slice W 23 7 = true := by decide +kernel
theorem s_23_8 : slice W 23 8 = true := by decide +kernel
theorem s_23_9 : slice W 23 9 = true := by decide +kernel
theorem c_23 : checkAt W 23 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 9 := hj
  match j, hj with
  | 0, _ => exact s_23_0
  | 1, _ => exact s_23_1
  | 2, _ => exact s_23_2
  | 3, _ => exact s_23_3
  | 4, _ => exact s_23_4
  | 5, _ => exact s_23_5
  | 6, _ => exact s_23_6
  | 7, _ => exact s_23_7
  | 8, _ => exact s_23_8
  | 9, _ => exact s_23_9
  | n+10, h => omega
end Tangram
