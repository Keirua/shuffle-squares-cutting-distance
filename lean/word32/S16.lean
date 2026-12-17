import Defs
namespace Tangram
theorem s_16_0 : slice W 16 0 = true := by decide +kernel
theorem s_16_1 : slice W 16 1 = true := by decide +kernel
theorem s_16_2 : slice W 16 2 = true := by decide +kernel
theorem s_16_3 : slice W 16 3 = true := by decide +kernel
theorem s_16_4 : slice W 16 4 = true := by decide +kernel
theorem s_16_5 : slice W 16 5 = true := by decide +kernel
theorem s_16_6 : slice W 16 6 = true := by decide +kernel
theorem s_16_7 : slice W 16 7 = true := by decide +kernel
theorem s_16_8 : slice W 16 8 = true := by decide +kernel
theorem s_16_9 : slice W 16 9 = true := by decide +kernel
theorem s_16_10 : slice W 16 10 = true := by decide +kernel
theorem s_16_11 : slice W 16 11 = true := by decide +kernel
theorem s_16_12 : slice W 16 12 = true := by decide +kernel
theorem s_16_13 : slice W 16 13 = true := by decide +kernel
theorem s_16_14 : slice W 16 14 = true := by decide +kernel
theorem s_16_15 : slice W 16 15 = true := by decide +kernel
theorem s_16_16 : slice W 16 16 = true := by decide +kernel
theorem c_16 : checkAt W 16 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 16 := hj
  match j, hj with
  | 0, _ => exact s_16_0
  | 1, _ => exact s_16_1
  | 2, _ => exact s_16_2
  | 3, _ => exact s_16_3
  | 4, _ => exact s_16_4
  | 5, _ => exact s_16_5
  | 6, _ => exact s_16_6
  | 7, _ => exact s_16_7
  | 8, _ => exact s_16_8
  | 9, _ => exact s_16_9
  | 10, _ => exact s_16_10
  | 11, _ => exact s_16_11
  | 12, _ => exact s_16_12
  | 13, _ => exact s_16_13
  | 14, _ => exact s_16_14
  | 15, _ => exact s_16_15
  | 16, _ => exact s_16_16
  | n+17, h => omega
end Tangram
