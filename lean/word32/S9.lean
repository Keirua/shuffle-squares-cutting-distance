import Defs
namespace Tangram
theorem s_9_0 : slice W 9 0 = true := by decide +kernel
theorem s_9_1 : slice W 9 1 = true := by decide +kernel
theorem s_9_2 : slice W 9 2 = true := by decide +kernel
theorem s_9_3 : slice W 9 3 = true := by decide +kernel
theorem s_9_4 : slice W 9 4 = true := by decide +kernel
theorem s_9_5 : slice W 9 5 = true := by decide +kernel
theorem s_9_6 : slice W 9 6 = true := by decide +kernel
theorem s_9_7 : slice W 9 7 = true := by decide +kernel
theorem s_9_8 : slice W 9 8 = true := by decide +kernel
theorem s_9_9 : slice W 9 9 = true := by decide +kernel
theorem s_9_10 : slice W 9 10 = true := by decide +kernel
theorem s_9_11 : slice W 9 11 = true := by decide +kernel
theorem s_9_12 : slice W 9 12 = true := by decide +kernel
theorem s_9_13 : slice W 9 13 = true := by decide +kernel
theorem s_9_14 : slice W 9 14 = true := by decide +kernel
theorem s_9_15 : slice W 9 15 = true := by decide +kernel
theorem s_9_16 : slice W 9 16 = true := by decide +kernel
theorem s_9_17 : slice W 9 17 = true := by decide +kernel
theorem s_9_18 : slice W 9 18 = true := by decide +kernel
theorem s_9_19 : slice W 9 19 = true := by decide +kernel
theorem s_9_20 : slice W 9 20 = true := by decide +kernel
theorem s_9_21 : slice W 9 21 = true := by decide +kernel
theorem s_9_22 : slice W 9 22 = true := by decide +kernel
theorem s_9_23 : slice W 9 23 = true := by decide +kernel
theorem c_9 : checkAt W 9 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 23 := hj
  match j, hj with
  | 0, _ => exact s_9_0
  | 1, _ => exact s_9_1
  | 2, _ => exact s_9_2
  | 3, _ => exact s_9_3
  | 4, _ => exact s_9_4
  | 5, _ => exact s_9_5
  | 6, _ => exact s_9_6
  | 7, _ => exact s_9_7
  | 8, _ => exact s_9_8
  | 9, _ => exact s_9_9
  | 10, _ => exact s_9_10
  | 11, _ => exact s_9_11
  | 12, _ => exact s_9_12
  | 13, _ => exact s_9_13
  | 14, _ => exact s_9_14
  | 15, _ => exact s_9_15
  | 16, _ => exact s_9_16
  | 17, _ => exact s_9_17
  | 18, _ => exact s_9_18
  | 19, _ => exact s_9_19
  | 20, _ => exact s_9_20
  | 21, _ => exact s_9_21
  | 22, _ => exact s_9_22
  | 23, _ => exact s_9_23
  | n+24, h => omega
end Tangram
