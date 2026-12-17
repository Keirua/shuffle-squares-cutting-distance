import Defs
namespace Tangram
theorem s_5_0 : slice W 5 0 = true := by decide +kernel
theorem s_5_1 : slice W 5 1 = true := by decide +kernel
theorem s_5_2 : slice W 5 2 = true := by decide +kernel
theorem s_5_3 : slice W 5 3 = true := by decide +kernel
theorem s_5_4 : slice W 5 4 = true := by decide +kernel
theorem s_5_5 : slice W 5 5 = true := by decide +kernel
theorem s_5_6 : slice W 5 6 = true := by decide +kernel
theorem s_5_7 : slice W 5 7 = true := by decide +kernel
theorem s_5_8 : slice W 5 8 = true := by decide +kernel
theorem s_5_9 : slice W 5 9 = true := by decide +kernel
theorem s_5_10 : slice W 5 10 = true := by decide +kernel
theorem s_5_11 : slice W 5 11 = true := by decide +kernel
theorem s_5_12 : slice W 5 12 = true := by decide +kernel
theorem s_5_13 : slice W 5 13 = true := by decide +kernel
theorem s_5_14 : slice W 5 14 = true := by decide +kernel
theorem s_5_15 : slice W 5 15 = true := by decide +kernel
theorem s_5_16 : slice W 5 16 = true := by decide +kernel
theorem s_5_17 : slice W 5 17 = true := by decide +kernel
theorem s_5_18 : slice W 5 18 = true := by decide +kernel
theorem s_5_19 : slice W 5 19 = true := by decide +kernel
theorem s_5_20 : slice W 5 20 = true := by decide +kernel
theorem s_5_21 : slice W 5 21 = true := by decide +kernel
theorem s_5_22 : slice W 5 22 = true := by decide +kernel
theorem s_5_23 : slice W 5 23 = true := by decide +kernel
theorem s_5_24 : slice W 5 24 = true := by decide +kernel
theorem s_5_25 : slice W 5 25 = true := by decide +kernel
theorem s_5_26 : slice W 5 26 = true := by decide +kernel
theorem s_5_27 : slice W 5 27 = true := by decide +kernel
theorem c_5 : checkAt W 5 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 27 := hj
  match j, hj with
  | 0, _ => exact s_5_0
  | 1, _ => exact s_5_1
  | 2, _ => exact s_5_2
  | 3, _ => exact s_5_3
  | 4, _ => exact s_5_4
  | 5, _ => exact s_5_5
  | 6, _ => exact s_5_6
  | 7, _ => exact s_5_7
  | 8, _ => exact s_5_8
  | 9, _ => exact s_5_9
  | 10, _ => exact s_5_10
  | 11, _ => exact s_5_11
  | 12, _ => exact s_5_12
  | 13, _ => exact s_5_13
  | 14, _ => exact s_5_14
  | 15, _ => exact s_5_15
  | 16, _ => exact s_5_16
  | 17, _ => exact s_5_17
  | 18, _ => exact s_5_18
  | 19, _ => exact s_5_19
  | 20, _ => exact s_5_20
  | 21, _ => exact s_5_21
  | 22, _ => exact s_5_22
  | 23, _ => exact s_5_23
  | 24, _ => exact s_5_24
  | 25, _ => exact s_5_25
  | 26, _ => exact s_5_26
  | 27, _ => exact s_5_27
  | n+28, h => omega
end Tangram
