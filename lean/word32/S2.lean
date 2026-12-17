import Defs
namespace Tangram
theorem s_2_0 : slice W 2 0 = true := by decide +kernel
theorem s_2_1 : slice W 2 1 = true := by decide +kernel
theorem s_2_2 : slice W 2 2 = true := by decide +kernel
theorem s_2_3 : slice W 2 3 = true := by decide +kernel
theorem s_2_4 : slice W 2 4 = true := by decide +kernel
theorem s_2_5 : slice W 2 5 = true := by decide +kernel
theorem s_2_6 : slice W 2 6 = true := by decide +kernel
theorem s_2_7 : slice W 2 7 = true := by decide +kernel
theorem s_2_8 : slice W 2 8 = true := by decide +kernel
theorem s_2_9 : slice W 2 9 = true := by decide +kernel
theorem s_2_10 : slice W 2 10 = true := by decide +kernel
theorem s_2_11 : slice W 2 11 = true := by decide +kernel
theorem s_2_12 : slice W 2 12 = true := by decide +kernel
theorem s_2_13 : slice W 2 13 = true := by decide +kernel
theorem s_2_14 : slice W 2 14 = true := by decide +kernel
theorem s_2_15 : slice W 2 15 = true := by decide +kernel
theorem s_2_16 : slice W 2 16 = true := by decide +kernel
theorem s_2_17 : slice W 2 17 = true := by decide +kernel
theorem s_2_18 : slice W 2 18 = true := by decide +kernel
theorem s_2_19 : slice W 2 19 = true := by decide +kernel
theorem s_2_20 : slice W 2 20 = true := by decide +kernel
theorem s_2_21 : slice W 2 21 = true := by decide +kernel
theorem s_2_22 : slice W 2 22 = true := by decide +kernel
theorem s_2_23 : slice W 2 23 = true := by decide +kernel
theorem s_2_24 : slice W 2 24 = true := by decide +kernel
theorem s_2_25 : slice W 2 25 = true := by decide +kernel
theorem s_2_26 : slice W 2 26 = true := by decide +kernel
theorem s_2_27 : slice W 2 27 = true := by decide +kernel
theorem s_2_28 : slice W 2 28 = true := by decide +kernel
theorem s_2_29 : slice W 2 29 = true := by decide +kernel
theorem s_2_30 : slice W 2 30 = true := by decide +kernel
theorem c_2 : checkAt W 2 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 30 := hj
  match j, hj with
  | 0, _ => exact s_2_0
  | 1, _ => exact s_2_1
  | 2, _ => exact s_2_2
  | 3, _ => exact s_2_3
  | 4, _ => exact s_2_4
  | 5, _ => exact s_2_5
  | 6, _ => exact s_2_6
  | 7, _ => exact s_2_7
  | 8, _ => exact s_2_8
  | 9, _ => exact s_2_9
  | 10, _ => exact s_2_10
  | 11, _ => exact s_2_11
  | 12, _ => exact s_2_12
  | 13, _ => exact s_2_13
  | 14, _ => exact s_2_14
  | 15, _ => exact s_2_15
  | 16, _ => exact s_2_16
  | 17, _ => exact s_2_17
  | 18, _ => exact s_2_18
  | 19, _ => exact s_2_19
  | 20, _ => exact s_2_20
  | 21, _ => exact s_2_21
  | 22, _ => exact s_2_22
  | 23, _ => exact s_2_23
  | 24, _ => exact s_2_24
  | 25, _ => exact s_2_25
  | 26, _ => exact s_2_26
  | 27, _ => exact s_2_27
  | 28, _ => exact s_2_28
  | 29, _ => exact s_2_29
  | 30, _ => exact s_2_30
  | n+31, h => omega
end Tangram
