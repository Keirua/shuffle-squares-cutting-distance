import Defs
namespace Tangram
theorem s_1_0 : slice W 1 0 = true := by decide +kernel
theorem s_1_1 : slice W 1 1 = true := by decide +kernel
theorem s_1_2 : slice W 1 2 = true := by decide +kernel
theorem s_1_3 : slice W 1 3 = true := by decide +kernel
theorem s_1_4 : slice W 1 4 = true := by decide +kernel
theorem s_1_5 : slice W 1 5 = true := by decide +kernel
theorem s_1_6 : slice W 1 6 = true := by decide +kernel
theorem s_1_7 : slice W 1 7 = true := by decide +kernel
theorem s_1_8 : slice W 1 8 = true := by decide +kernel
theorem s_1_9 : slice W 1 9 = true := by decide +kernel
theorem s_1_10 : slice W 1 10 = true := by decide +kernel
theorem s_1_11 : slice W 1 11 = true := by decide +kernel
theorem s_1_12 : slice W 1 12 = true := by decide +kernel
theorem s_1_13 : slice W 1 13 = true := by decide +kernel
theorem s_1_14 : slice W 1 14 = true := by decide +kernel
theorem s_1_15 : slice W 1 15 = true := by decide +kernel
theorem s_1_16 : slice W 1 16 = true := by decide +kernel
theorem s_1_17 : slice W 1 17 = true := by decide +kernel
theorem s_1_18 : slice W 1 18 = true := by decide +kernel
theorem s_1_19 : slice W 1 19 = true := by decide +kernel
theorem s_1_20 : slice W 1 20 = true := by decide +kernel
theorem s_1_21 : slice W 1 21 = true := by decide +kernel
theorem s_1_22 : slice W 1 22 = true := by decide +kernel
theorem s_1_23 : slice W 1 23 = true := by decide +kernel
theorem s_1_24 : slice W 1 24 = true := by decide +kernel
theorem s_1_25 : slice W 1 25 = true := by decide +kernel
theorem s_1_26 : slice W 1 26 = true := by decide +kernel
theorem s_1_27 : slice W 1 27 = true := by decide +kernel
theorem s_1_28 : slice W 1 28 = true := by decide +kernel
theorem s_1_29 : slice W 1 29 = true := by decide +kernel
theorem s_1_30 : slice W 1 30 = true := by decide +kernel
theorem s_1_31 : slice W 1 31 = true := by decide +kernel
theorem c_1 : checkAt W 1 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 31 := hj
  match j, hj with
  | 0, _ => exact s_1_0
  | 1, _ => exact s_1_1
  | 2, _ => exact s_1_2
  | 3, _ => exact s_1_3
  | 4, _ => exact s_1_4
  | 5, _ => exact s_1_5
  | 6, _ => exact s_1_6
  | 7, _ => exact s_1_7
  | 8, _ => exact s_1_8
  | 9, _ => exact s_1_9
  | 10, _ => exact s_1_10
  | 11, _ => exact s_1_11
  | 12, _ => exact s_1_12
  | 13, _ => exact s_1_13
  | 14, _ => exact s_1_14
  | 15, _ => exact s_1_15
  | 16, _ => exact s_1_16
  | 17, _ => exact s_1_17
  | 18, _ => exact s_1_18
  | 19, _ => exact s_1_19
  | 20, _ => exact s_1_20
  | 21, _ => exact s_1_21
  | 22, _ => exact s_1_22
  | 23, _ => exact s_1_23
  | 24, _ => exact s_1_24
  | 25, _ => exact s_1_25
  | 26, _ => exact s_1_26
  | 27, _ => exact s_1_27
  | 28, _ => exact s_1_28
  | 29, _ => exact s_1_29
  | 30, _ => exact s_1_30
  | 31, _ => exact s_1_31
  | n+32, h => omega
end Tangram
