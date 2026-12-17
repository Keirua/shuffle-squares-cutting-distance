import Defs
namespace Tangram
theorem s_15_0 : slice W 15 0 = true := by decide +kernel
theorem s_15_1 : slice W 15 1 = true := by decide +kernel
theorem s_15_2 : slice W 15 2 = true := by decide +kernel
theorem s_15_3 : slice W 15 3 = true := by decide +kernel
theorem s_15_4 : slice W 15 4 = true := by decide +kernel
theorem s_15_5 : slice W 15 5 = true := by decide +kernel
theorem s_15_6 : slice W 15 6 = true := by decide +kernel
theorem s_15_7 : slice W 15 7 = true := by decide +kernel
theorem s_15_8 : slice W 15 8 = true := by decide +kernel
theorem s_15_9 : slice W 15 9 = true := by decide +kernel
theorem s_15_10 : slice W 15 10 = true := by decide +kernel
theorem s_15_11 : slice W 15 11 = true := by decide +kernel
theorem s_15_12 : slice W 15 12 = true := by decide +kernel
theorem s_15_13 : slice W 15 13 = true := by decide +kernel
theorem s_15_14 : slice W 15 14 = true := by decide +kernel
theorem s_15_15 : slice W 15 15 = true := by decide +kernel
theorem s_15_16 : slice W 15 16 = true := by decide +kernel
theorem s_15_17 : slice W 15 17 = true := by decide +kernel
theorem c_15 : checkAt W 15 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 17 := hj
  match j, hj with
  | 0, _ => exact s_15_0
  | 1, _ => exact s_15_1
  | 2, _ => exact s_15_2
  | 3, _ => exact s_15_3
  | 4, _ => exact s_15_4
  | 5, _ => exact s_15_5
  | 6, _ => exact s_15_6
  | 7, _ => exact s_15_7
  | 8, _ => exact s_15_8
  | 9, _ => exact s_15_9
  | 10, _ => exact s_15_10
  | 11, _ => exact s_15_11
  | 12, _ => exact s_15_12
  | 13, _ => exact s_15_13
  | 14, _ => exact s_15_14
  | 15, _ => exact s_15_15
  | 16, _ => exact s_15_16
  | 17, _ => exact s_15_17
  | n+18, h => omega
end Tangram
