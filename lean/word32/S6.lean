import Defs
namespace Tangram
theorem s_6_0 : slice W 6 0 = true := by decide +kernel
theorem s_6_1 : slice W 6 1 = true := by decide +kernel
theorem s_6_2 : slice W 6 2 = true := by decide +kernel
theorem s_6_3 : slice W 6 3 = true := by decide +kernel
theorem s_6_4 : slice W 6 4 = true := by decide +kernel
theorem s_6_5 : slice W 6 5 = true := by decide +kernel
theorem s_6_6 : slice W 6 6 = true := by decide +kernel
theorem s_6_7 : slice W 6 7 = true := by decide +kernel
theorem s_6_8 : slice W 6 8 = true := by decide +kernel
theorem s_6_9 : slice W 6 9 = true := by decide +kernel
theorem s_6_10 : slice W 6 10 = true := by decide +kernel
theorem s_6_11 : slice W 6 11 = true := by decide +kernel
theorem s_6_12 : slice W 6 12 = true := by decide +kernel
theorem s_6_13 : slice W 6 13 = true := by decide +kernel
theorem s_6_14 : slice W 6 14 = true := by decide +kernel
theorem s_6_15 : slice W 6 15 = true := by decide +kernel
theorem s_6_16 : slice W 6 16 = true := by decide +kernel
theorem s_6_17 : slice W 6 17 = true := by decide +kernel
theorem s_6_18 : slice W 6 18 = true := by decide +kernel
theorem s_6_19 : slice W 6 19 = true := by decide +kernel
theorem s_6_20 : slice W 6 20 = true := by decide +kernel
theorem s_6_21 : slice W 6 21 = true := by decide +kernel
theorem s_6_22 : slice W 6 22 = true := by decide +kernel
theorem s_6_23 : slice W 6 23 = true := by decide +kernel
theorem s_6_24 : slice W 6 24 = true := by decide +kernel
theorem s_6_25 : slice W 6 25 = true := by decide +kernel
theorem s_6_26 : slice W 6 26 = true := by decide +kernel
theorem c_6 : checkAt W 6 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 26 := hj
  match j, hj with
  | 0, _ => exact s_6_0
  | 1, _ => exact s_6_1
  | 2, _ => exact s_6_2
  | 3, _ => exact s_6_3
  | 4, _ => exact s_6_4
  | 5, _ => exact s_6_5
  | 6, _ => exact s_6_6
  | 7, _ => exact s_6_7
  | 8, _ => exact s_6_8
  | 9, _ => exact s_6_9
  | 10, _ => exact s_6_10
  | 11, _ => exact s_6_11
  | 12, _ => exact s_6_12
  | 13, _ => exact s_6_13
  | 14, _ => exact s_6_14
  | 15, _ => exact s_6_15
  | 16, _ => exact s_6_16
  | 17, _ => exact s_6_17
  | 18, _ => exact s_6_18
  | 19, _ => exact s_6_19
  | 20, _ => exact s_6_20
  | 21, _ => exact s_6_21
  | 22, _ => exact s_6_22
  | 23, _ => exact s_6_23
  | 24, _ => exact s_6_24
  | 25, _ => exact s_6_25
  | 26, _ => exact s_6_26
  | n+27, h => omega
end Tangram
