import Defs
namespace Tangram
theorem s_10_0 : slice W 10 0 = true := by decide +kernel
theorem s_10_1 : slice W 10 1 = true := by decide +kernel
theorem s_10_2 : slice W 10 2 = true := by decide +kernel
theorem s_10_3 : slice W 10 3 = true := by decide +kernel
theorem s_10_4 : slice W 10 4 = true := by decide +kernel
theorem s_10_5 : slice W 10 5 = true := by decide +kernel
theorem s_10_6 : slice W 10 6 = true := by decide +kernel
theorem s_10_7 : slice W 10 7 = true := by decide +kernel
theorem s_10_8 : slice W 10 8 = true := by decide +kernel
theorem s_10_9 : slice W 10 9 = true := by decide +kernel
theorem s_10_10 : slice W 10 10 = true := by decide +kernel
theorem s_10_11 : slice W 10 11 = true := by decide +kernel
theorem s_10_12 : slice W 10 12 = true := by decide +kernel
theorem s_10_13 : slice W 10 13 = true := by decide +kernel
theorem s_10_14 : slice W 10 14 = true := by decide +kernel
theorem s_10_15 : slice W 10 15 = true := by decide +kernel
theorem s_10_16 : slice W 10 16 = true := by decide +kernel
theorem s_10_17 : slice W 10 17 = true := by decide +kernel
theorem s_10_18 : slice W 10 18 = true := by decide +kernel
theorem s_10_19 : slice W 10 19 = true := by decide +kernel
theorem s_10_20 : slice W 10 20 = true := by decide +kernel
theorem s_10_21 : slice W 10 21 = true := by decide +kernel
theorem s_10_22 : slice W 10 22 = true := by decide +kernel
theorem c_10 : checkAt W 10 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 22 := hj
  match j, hj with
  | 0, _ => exact s_10_0
  | 1, _ => exact s_10_1
  | 2, _ => exact s_10_2
  | 3, _ => exact s_10_3
  | 4, _ => exact s_10_4
  | 5, _ => exact s_10_5
  | 6, _ => exact s_10_6
  | 7, _ => exact s_10_7
  | 8, _ => exact s_10_8
  | 9, _ => exact s_10_9
  | 10, _ => exact s_10_10
  | 11, _ => exact s_10_11
  | 12, _ => exact s_10_12
  | 13, _ => exact s_10_13
  | 14, _ => exact s_10_14
  | 15, _ => exact s_10_15
  | 16, _ => exact s_10_16
  | 17, _ => exact s_10_17
  | 18, _ => exact s_10_18
  | 19, _ => exact s_10_19
  | 20, _ => exact s_10_20
  | 21, _ => exact s_10_21
  | 22, _ => exact s_10_22
  | n+23, h => omega
end Tangram
