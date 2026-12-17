import Defs
namespace Tangram
theorem s_7_0 : slice W 7 0 = true := by decide +kernel
theorem s_7_1 : slice W 7 1 = true := by decide +kernel
theorem s_7_2 : slice W 7 2 = true := by decide +kernel
theorem s_7_3 : slice W 7 3 = true := by decide +kernel
theorem s_7_4 : slice W 7 4 = true := by decide +kernel
theorem s_7_5 : slice W 7 5 = true := by decide +kernel
theorem s_7_6 : slice W 7 6 = true := by decide +kernel
theorem s_7_7 : slice W 7 7 = true := by decide +kernel
theorem s_7_8 : slice W 7 8 = true := by decide +kernel
theorem s_7_9 : slice W 7 9 = true := by decide +kernel
theorem s_7_10 : slice W 7 10 = true := by decide +kernel
theorem s_7_11 : slice W 7 11 = true := by decide +kernel
theorem s_7_12 : slice W 7 12 = true := by decide +kernel
theorem s_7_13 : slice W 7 13 = true := by decide +kernel
theorem s_7_14 : slice W 7 14 = true := by decide +kernel
theorem s_7_15 : slice W 7 15 = true := by decide +kernel
theorem s_7_16 : slice W 7 16 = true := by decide +kernel
theorem s_7_17 : slice W 7 17 = true := by decide +kernel
theorem s_7_18 : slice W 7 18 = true := by decide +kernel
theorem s_7_19 : slice W 7 19 = true := by decide +kernel
theorem s_7_20 : slice W 7 20 = true := by decide +kernel
theorem s_7_21 : slice W 7 21 = true := by decide +kernel
theorem s_7_22 : slice W 7 22 = true := by decide +kernel
theorem s_7_23 : slice W 7 23 = true := by decide +kernel
theorem s_7_24 : slice W 7 24 = true := by decide +kernel
theorem s_7_25 : slice W 7 25 = true := by decide +kernel
theorem c_7 : checkAt W 7 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 25 := hj
  match j, hj with
  | 0, _ => exact s_7_0
  | 1, _ => exact s_7_1
  | 2, _ => exact s_7_2
  | 3, _ => exact s_7_3
  | 4, _ => exact s_7_4
  | 5, _ => exact s_7_5
  | 6, _ => exact s_7_6
  | 7, _ => exact s_7_7
  | 8, _ => exact s_7_8
  | 9, _ => exact s_7_9
  | 10, _ => exact s_7_10
  | 11, _ => exact s_7_11
  | 12, _ => exact s_7_12
  | 13, _ => exact s_7_13
  | 14, _ => exact s_7_14
  | 15, _ => exact s_7_15
  | 16, _ => exact s_7_16
  | 17, _ => exact s_7_17
  | 18, _ => exact s_7_18
  | 19, _ => exact s_7_19
  | 20, _ => exact s_7_20
  | 21, _ => exact s_7_21
  | 22, _ => exact s_7_22
  | 23, _ => exact s_7_23
  | 24, _ => exact s_7_24
  | 25, _ => exact s_7_25
  | n+26, h => omega
end Tangram
