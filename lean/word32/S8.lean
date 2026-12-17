import Defs
namespace Tangram
theorem s_8_0 : slice W 8 0 = true := by decide +kernel
theorem s_8_1 : slice W 8 1 = true := by decide +kernel
theorem s_8_2 : slice W 8 2 = true := by decide +kernel
theorem s_8_3 : slice W 8 3 = true := by decide +kernel
theorem s_8_4 : slice W 8 4 = true := by decide +kernel
theorem s_8_5 : slice W 8 5 = true := by decide +kernel
theorem s_8_6 : slice W 8 6 = true := by decide +kernel
theorem s_8_7 : slice W 8 7 = true := by decide +kernel
theorem s_8_8 : slice W 8 8 = true := by decide +kernel
theorem s_8_9 : slice W 8 9 = true := by decide +kernel
theorem s_8_10 : slice W 8 10 = true := by decide +kernel
theorem s_8_11 : slice W 8 11 = true := by decide +kernel
theorem s_8_12 : slice W 8 12 = true := by decide +kernel
theorem s_8_13 : slice W 8 13 = true := by decide +kernel
theorem s_8_14 : slice W 8 14 = true := by decide +kernel
theorem s_8_15 : slice W 8 15 = true := by decide +kernel
theorem s_8_16 : slice W 8 16 = true := by decide +kernel
theorem s_8_17 : slice W 8 17 = true := by decide +kernel
theorem s_8_18 : slice W 8 18 = true := by decide +kernel
theorem s_8_19 : slice W 8 19 = true := by decide +kernel
theorem s_8_20 : slice W 8 20 = true := by decide +kernel
theorem s_8_21 : slice W 8 21 = true := by decide +kernel
theorem s_8_22 : slice W 8 22 = true := by decide +kernel
theorem s_8_23 : slice W 8 23 = true := by decide +kernel
theorem s_8_24 : slice W 8 24 = true := by decide +kernel
theorem c_8 : checkAt W 8 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 24 := hj
  match j, hj with
  | 0, _ => exact s_8_0
  | 1, _ => exact s_8_1
  | 2, _ => exact s_8_2
  | 3, _ => exact s_8_3
  | 4, _ => exact s_8_4
  | 5, _ => exact s_8_5
  | 6, _ => exact s_8_6
  | 7, _ => exact s_8_7
  | 8, _ => exact s_8_8
  | 9, _ => exact s_8_9
  | 10, _ => exact s_8_10
  | 11, _ => exact s_8_11
  | 12, _ => exact s_8_12
  | 13, _ => exact s_8_13
  | 14, _ => exact s_8_14
  | 15, _ => exact s_8_15
  | 16, _ => exact s_8_16
  | 17, _ => exact s_8_17
  | 18, _ => exact s_8_18
  | 19, _ => exact s_8_19
  | 20, _ => exact s_8_20
  | 21, _ => exact s_8_21
  | 22, _ => exact s_8_22
  | 23, _ => exact s_8_23
  | 24, _ => exact s_8_24
  | n+25, h => omega
end Tangram
