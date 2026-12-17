import Defs
namespace Tangram
theorem s_18_0 : slice W 18 0 = true := by decide +kernel
theorem s_18_1 : slice W 18 1 = true := by decide +kernel
theorem s_18_2 : slice W 18 2 = true := by decide +kernel
theorem s_18_3 : slice W 18 3 = true := by decide +kernel
theorem s_18_4 : slice W 18 4 = true := by decide +kernel
theorem s_18_5 : slice W 18 5 = true := by decide +kernel
theorem s_18_6 : slice W 18 6 = true := by decide +kernel
theorem s_18_7 : slice W 18 7 = true := by decide +kernel
theorem s_18_8 : slice W 18 8 = true := by decide +kernel
theorem s_18_9 : slice W 18 9 = true := by decide +kernel
theorem s_18_10 : slice W 18 10 = true := by decide +kernel
theorem s_18_11 : slice W 18 11 = true := by decide +kernel
theorem s_18_12 : slice W 18 12 = true := by decide +kernel
theorem s_18_13 : slice W 18 13 = true := by decide +kernel
theorem s_18_14 : slice W 18 14 = true := by decide +kernel
theorem c_18 : checkAt W 18 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 14 := hj
  match j, hj with
  | 0, _ => exact s_18_0
  | 1, _ => exact s_18_1
  | 2, _ => exact s_18_2
  | 3, _ => exact s_18_3
  | 4, _ => exact s_18_4
  | 5, _ => exact s_18_5
  | 6, _ => exact s_18_6
  | 7, _ => exact s_18_7
  | 8, _ => exact s_18_8
  | 9, _ => exact s_18_9
  | 10, _ => exact s_18_10
  | 11, _ => exact s_18_11
  | 12, _ => exact s_18_12
  | 13, _ => exact s_18_13
  | 14, _ => exact s_18_14
  | n+15, h => omega
end Tangram
