import Defs
namespace Tangram
theorem s_13_0 : slice W 13 0 = true := by decide +kernel
theorem s_13_1 : slice W 13 1 = true := by decide +kernel
theorem s_13_2 : slice W 13 2 = true := by decide +kernel
theorem s_13_3 : slice W 13 3 = true := by decide +kernel
theorem s_13_4 : slice W 13 4 = true := by decide +kernel
theorem s_13_5 : slice W 13 5 = true := by decide +kernel
theorem s_13_6 : slice W 13 6 = true := by decide +kernel
theorem s_13_7 : slice W 13 7 = true := by decide +kernel
theorem s_13_8 : slice W 13 8 = true := by decide +kernel
theorem s_13_9 : slice W 13 9 = true := by decide +kernel
theorem s_13_10 : slice W 13 10 = true := by decide +kernel
theorem s_13_11 : slice W 13 11 = true := by decide +kernel
theorem s_13_12 : slice W 13 12 = true := by decide +kernel
theorem s_13_13 : slice W 13 13 = true := by decide +kernel
theorem s_13_14 : slice W 13 14 = true := by decide +kernel
theorem s_13_15 : slice W 13 15 = true := by decide +kernel
theorem s_13_16 : slice W 13 16 = true := by decide +kernel
theorem s_13_17 : slice W 13 17 = true := by decide +kernel
theorem s_13_18 : slice W 13 18 = true := by decide +kernel
theorem s_13_19 : slice W 13 19 = true := by decide +kernel
theorem c_13 : checkAt W 13 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 19 := hj
  match j, hj with
  | 0, _ => exact s_13_0
  | 1, _ => exact s_13_1
  | 2, _ => exact s_13_2
  | 3, _ => exact s_13_3
  | 4, _ => exact s_13_4
  | 5, _ => exact s_13_5
  | 6, _ => exact s_13_6
  | 7, _ => exact s_13_7
  | 8, _ => exact s_13_8
  | 9, _ => exact s_13_9
  | 10, _ => exact s_13_10
  | 11, _ => exact s_13_11
  | 12, _ => exact s_13_12
  | 13, _ => exact s_13_13
  | 14, _ => exact s_13_14
  | 15, _ => exact s_13_15
  | 16, _ => exact s_13_16
  | 17, _ => exact s_13_17
  | 18, _ => exact s_13_18
  | 19, _ => exact s_13_19
  | n+20, h => omega
end Tangram
