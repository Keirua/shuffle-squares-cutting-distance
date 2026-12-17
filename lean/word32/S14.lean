import Defs
namespace Tangram
theorem s_14_0 : slice W 14 0 = true := by decide +kernel
theorem s_14_1 : slice W 14 1 = true := by decide +kernel
theorem s_14_2 : slice W 14 2 = true := by decide +kernel
theorem s_14_3 : slice W 14 3 = true := by decide +kernel
theorem s_14_4 : slice W 14 4 = true := by decide +kernel
theorem s_14_5 : slice W 14 5 = true := by decide +kernel
theorem s_14_6 : slice W 14 6 = true := by decide +kernel
theorem s_14_7 : slice W 14 7 = true := by decide +kernel
theorem s_14_8 : slice W 14 8 = true := by decide +kernel
theorem s_14_9 : slice W 14 9 = true := by decide +kernel
theorem s_14_10 : slice W 14 10 = true := by decide +kernel
theorem s_14_11 : slice W 14 11 = true := by decide +kernel
theorem s_14_12 : slice W 14 12 = true := by decide +kernel
theorem s_14_13 : slice W 14 13 = true := by decide +kernel
theorem s_14_14 : slice W 14 14 = true := by decide +kernel
theorem s_14_15 : slice W 14 15 = true := by decide +kernel
theorem s_14_16 : slice W 14 16 = true := by decide +kernel
theorem s_14_17 : slice W 14 17 = true := by decide +kernel
theorem s_14_18 : slice W 14 18 = true := by decide +kernel
theorem c_14 : checkAt W 14 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 18 := hj
  match j, hj with
  | 0, _ => exact s_14_0
  | 1, _ => exact s_14_1
  | 2, _ => exact s_14_2
  | 3, _ => exact s_14_3
  | 4, _ => exact s_14_4
  | 5, _ => exact s_14_5
  | 6, _ => exact s_14_6
  | 7, _ => exact s_14_7
  | 8, _ => exact s_14_8
  | 9, _ => exact s_14_9
  | 10, _ => exact s_14_10
  | 11, _ => exact s_14_11
  | 12, _ => exact s_14_12
  | 13, _ => exact s_14_13
  | 14, _ => exact s_14_14
  | 15, _ => exact s_14_15
  | 16, _ => exact s_14_16
  | 17, _ => exact s_14_17
  | 18, _ => exact s_14_18
  | n+19, h => omega
end Tangram
