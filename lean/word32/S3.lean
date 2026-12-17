import Defs
namespace Tangram
theorem s_3_0 : slice W 3 0 = true := by decide +kernel
theorem s_3_1 : slice W 3 1 = true := by decide +kernel
theorem s_3_2 : slice W 3 2 = true := by decide +kernel
theorem s_3_3 : slice W 3 3 = true := by decide +kernel
theorem s_3_4 : slice W 3 4 = true := by decide +kernel
theorem s_3_5 : slice W 3 5 = true := by decide +kernel
theorem s_3_6 : slice W 3 6 = true := by decide +kernel
theorem s_3_7 : slice W 3 7 = true := by decide +kernel
theorem s_3_8 : slice W 3 8 = true := by decide +kernel
theorem s_3_9 : slice W 3 9 = true := by decide +kernel
theorem s_3_10 : slice W 3 10 = true := by decide +kernel
theorem s_3_11 : slice W 3 11 = true := by decide +kernel
theorem s_3_12 : slice W 3 12 = true := by decide +kernel
theorem s_3_13 : slice W 3 13 = true := by decide +kernel
theorem s_3_14 : slice W 3 14 = true := by decide +kernel
theorem s_3_15 : slice W 3 15 = true := by decide +kernel
theorem s_3_16 : slice W 3 16 = true := by decide +kernel
theorem s_3_17 : slice W 3 17 = true := by decide +kernel
theorem s_3_18 : slice W 3 18 = true := by decide +kernel
theorem s_3_19 : slice W 3 19 = true := by decide +kernel
theorem s_3_20 : slice W 3 20 = true := by decide +kernel
theorem s_3_21 : slice W 3 21 = true := by decide +kernel
theorem s_3_22 : slice W 3 22 = true := by decide +kernel
theorem s_3_23 : slice W 3 23 = true := by decide +kernel
theorem s_3_24 : slice W 3 24 = true := by decide +kernel
theorem s_3_25 : slice W 3 25 = true := by decide +kernel
theorem s_3_26 : slice W 3 26 = true := by decide +kernel
theorem s_3_27 : slice W 3 27 = true := by decide +kernel
theorem s_3_28 : slice W 3 28 = true := by decide +kernel
theorem s_3_29 : slice W 3 29 = true := by decide +kernel
theorem c_3 : checkAt W 3 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 29 := hj
  match j, hj with
  | 0, _ => exact s_3_0
  | 1, _ => exact s_3_1
  | 2, _ => exact s_3_2
  | 3, _ => exact s_3_3
  | 4, _ => exact s_3_4
  | 5, _ => exact s_3_5
  | 6, _ => exact s_3_6
  | 7, _ => exact s_3_7
  | 8, _ => exact s_3_8
  | 9, _ => exact s_3_9
  | 10, _ => exact s_3_10
  | 11, _ => exact s_3_11
  | 12, _ => exact s_3_12
  | 13, _ => exact s_3_13
  | 14, _ => exact s_3_14
  | 15, _ => exact s_3_15
  | 16, _ => exact s_3_16
  | 17, _ => exact s_3_17
  | 18, _ => exact s_3_18
  | 19, _ => exact s_3_19
  | 20, _ => exact s_3_20
  | 21, _ => exact s_3_21
  | 22, _ => exact s_3_22
  | 23, _ => exact s_3_23
  | 24, _ => exact s_3_24
  | 25, _ => exact s_3_25
  | 26, _ => exact s_3_26
  | 27, _ => exact s_3_27
  | 28, _ => exact s_3_28
  | 29, _ => exact s_3_29
  | n+30, h => omega
end Tangram
