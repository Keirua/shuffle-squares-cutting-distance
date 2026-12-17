import Defs
namespace Tangram
theorem s_4_0 : slice W 4 0 = true := by decide +kernel
theorem s_4_1 : slice W 4 1 = true := by decide +kernel
theorem s_4_2 : slice W 4 2 = true := by decide +kernel
theorem s_4_3 : slice W 4 3 = true := by decide +kernel
theorem s_4_4 : slice W 4 4 = true := by decide +kernel
theorem s_4_5 : slice W 4 5 = true := by decide +kernel
theorem s_4_6 : slice W 4 6 = true := by decide +kernel
theorem s_4_7 : slice W 4 7 = true := by decide +kernel
theorem s_4_8 : slice W 4 8 = true := by decide +kernel
theorem s_4_9 : slice W 4 9 = true := by decide +kernel
theorem s_4_10 : slice W 4 10 = true := by decide +kernel
theorem s_4_11 : slice W 4 11 = true := by decide +kernel
theorem s_4_12 : slice W 4 12 = true := by decide +kernel
theorem s_4_13 : slice W 4 13 = true := by decide +kernel
theorem s_4_14 : slice W 4 14 = true := by decide +kernel
theorem s_4_15 : slice W 4 15 = true := by decide +kernel
theorem s_4_16 : slice W 4 16 = true := by decide +kernel
theorem s_4_17 : slice W 4 17 = true := by decide +kernel
theorem s_4_18 : slice W 4 18 = true := by decide +kernel
theorem s_4_19 : slice W 4 19 = true := by decide +kernel
theorem s_4_20 : slice W 4 20 = true := by decide +kernel
theorem s_4_21 : slice W 4 21 = true := by decide +kernel
theorem s_4_22 : slice W 4 22 = true := by decide +kernel
theorem s_4_23 : slice W 4 23 = true := by decide +kernel
theorem s_4_24 : slice W 4 24 = true := by decide +kernel
theorem s_4_25 : slice W 4 25 = true := by decide +kernel
theorem s_4_26 : slice W 4 26 = true := by decide +kernel
theorem s_4_27 : slice W 4 27 = true := by decide +kernel
theorem s_4_28 : slice W 4 28 = true := by decide +kernel
theorem c_4 : checkAt W 4 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 28 := hj
  match j, hj with
  | 0, _ => exact s_4_0
  | 1, _ => exact s_4_1
  | 2, _ => exact s_4_2
  | 3, _ => exact s_4_3
  | 4, _ => exact s_4_4
  | 5, _ => exact s_4_5
  | 6, _ => exact s_4_6
  | 7, _ => exact s_4_7
  | 8, _ => exact s_4_8
  | 9, _ => exact s_4_9
  | 10, _ => exact s_4_10
  | 11, _ => exact s_4_11
  | 12, _ => exact s_4_12
  | 13, _ => exact s_4_13
  | 14, _ => exact s_4_14
  | 15, _ => exact s_4_15
  | 16, _ => exact s_4_16
  | 17, _ => exact s_4_17
  | 18, _ => exact s_4_18
  | 19, _ => exact s_4_19
  | 20, _ => exact s_4_20
  | 21, _ => exact s_4_21
  | 22, _ => exact s_4_22
  | 23, _ => exact s_4_23
  | 24, _ => exact s_4_24
  | 25, _ => exact s_4_25
  | 26, _ => exact s_4_26
  | 27, _ => exact s_4_27
  | 28, _ => exact s_4_28
  | n+29, h => omega
end Tangram
