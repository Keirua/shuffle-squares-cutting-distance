import Defs
namespace Tangram
theorem s_20_0 : slice W 20 0 = true := by decide +kernel
theorem s_20_1 : slice W 20 1 = true := by decide +kernel
theorem s_20_2 : slice W 20 2 = true := by decide +kernel
theorem s_20_3 : slice W 20 3 = true := by decide +kernel
theorem s_20_4 : slice W 20 4 = true := by decide +kernel
theorem s_20_5 : slice W 20 5 = true := by decide +kernel
theorem s_20_6 : slice W 20 6 = true := by decide +kernel
theorem s_20_7 : slice W 20 7 = true := by decide +kernel
theorem s_20_8 : slice W 20 8 = true := by decide +kernel
theorem s_20_9 : slice W 20 9 = true := by decide +kernel
theorem s_20_10 : slice W 20 10 = true := by decide +kernel
theorem s_20_11 : slice W 20 11 = true := by decide +kernel
theorem s_20_12 : slice W 20 12 = true := by decide +kernel
theorem c_20 : checkAt W 20 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 12 := hj
  match j, hj with
  | 0, _ => exact s_20_0
  | 1, _ => exact s_20_1
  | 2, _ => exact s_20_2
  | 3, _ => exact s_20_3
  | 4, _ => exact s_20_4
  | 5, _ => exact s_20_5
  | 6, _ => exact s_20_6
  | 7, _ => exact s_20_7
  | 8, _ => exact s_20_8
  | 9, _ => exact s_20_9
  | 10, _ => exact s_20_10
  | 11, _ => exact s_20_11
  | 12, _ => exact s_20_12
  | n+13, h => omega
end Tangram
