import Defs
namespace Tangram
theorem s_0_0 : slice W 0 0 = true := by decide +kernel
theorem s_0_1 : slice W 0 1 = true := by decide +kernel
theorem s_0_2 : slice W 0 2 = true := by decide +kernel
theorem s_0_3 : slice W 0 3 = true := by decide +kernel
theorem s_0_4 : slice W 0 4 = true := by decide +kernel
theorem s_0_5 : slice W 0 5 = true := by decide +kernel
theorem s_0_6 : slice W 0 6 = true := by decide +kernel
theorem s_0_7 : slice W 0 7 = true := by decide +kernel
theorem s_0_8 : slice W 0 8 = true := by decide +kernel
theorem s_0_9 : slice W 0 9 = true := by decide +kernel
theorem s_0_10 : slice W 0 10 = true := by decide +kernel
theorem s_0_11 : slice W 0 11 = true := by decide +kernel
theorem s_0_12 : slice W 0 12 = true := by decide +kernel
theorem s_0_13 : slice W 0 13 = true := by decide +kernel
theorem s_0_14 : slice W 0 14 = true := by decide +kernel
theorem s_0_15 : slice W 0 15 = true := by decide +kernel
theorem s_0_16 : slice W 0 16 = true := by decide +kernel
theorem s_0_17 : slice W 0 17 = true := by decide +kernel
theorem s_0_18 : slice W 0 18 = true := by decide +kernel
theorem s_0_19 : slice W 0 19 = true := by decide +kernel
theorem s_0_20 : slice W 0 20 = true := by decide +kernel
theorem s_0_21 : slice W 0 21 = true := by decide +kernel
theorem s_0_22 : slice W 0 22 = true := by decide +kernel
theorem s_0_23 : slice W 0 23 = true := by decide +kernel
theorem s_0_24 : slice W 0 24 = true := by decide +kernel
theorem s_0_25 : slice W 0 25 = true := by decide +kernel
theorem s_0_26 : slice W 0 26 = true := by decide +kernel
theorem s_0_27 : slice W 0 27 = true := by decide +kernel
theorem s_0_28 : slice W 0 28 = true := by decide +kernel
theorem s_0_29 : slice W 0 29 = true := by decide +kernel
theorem s_0_30 : slice W 0 30 = true := by decide +kernel
theorem s_0_31 : slice W 0 31 = true := by decide +kernel
theorem s_0_32 : slice W 0 32 = true := by decide +kernel
theorem c_0 : checkAt W 0 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 32 := hj
  match j, hj with
  | 0, _ => exact s_0_0
  | 1, _ => exact s_0_1
  | 2, _ => exact s_0_2
  | 3, _ => exact s_0_3
  | 4, _ => exact s_0_4
  | 5, _ => exact s_0_5
  | 6, _ => exact s_0_6
  | 7, _ => exact s_0_7
  | 8, _ => exact s_0_8
  | 9, _ => exact s_0_9
  | 10, _ => exact s_0_10
  | 11, _ => exact s_0_11
  | 12, _ => exact s_0_12
  | 13, _ => exact s_0_13
  | 14, _ => exact s_0_14
  | 15, _ => exact s_0_15
  | 16, _ => exact s_0_16
  | 17, _ => exact s_0_17
  | 18, _ => exact s_0_18
  | 19, _ => exact s_0_19
  | 20, _ => exact s_0_20
  | 21, _ => exact s_0_21
  | 22, _ => exact s_0_22
  | 23, _ => exact s_0_23
  | 24, _ => exact s_0_24
  | 25, _ => exact s_0_25
  | 26, _ => exact s_0_26
  | 27, _ => exact s_0_27
  | 28, _ => exact s_0_28
  | 29, _ => exact s_0_29
  | 30, _ => exact s_0_30
  | 31, _ => exact s_0_31
  | 32, _ => exact s_0_32
  | n+33, h => omega
end Tangram
