import Defs
namespace Tangram
theorem s_11_0 : slice W 11 0 = true := by decide +kernel
theorem s_11_1 : slice W 11 1 = true := by decide +kernel
theorem s_11_2 : slice W 11 2 = true := by decide +kernel
theorem s_11_3 : slice W 11 3 = true := by decide +kernel
theorem s_11_4 : slice W 11 4 = true := by decide +kernel
theorem s_11_5 : slice W 11 5 = true := by decide +kernel
theorem s_11_6 : slice W 11 6 = true := by decide +kernel
theorem s_11_7 : slice W 11 7 = true := by decide +kernel
theorem s_11_8 : slice W 11 8 = true := by decide +kernel
theorem s_11_9 : slice W 11 9 = true := by decide +kernel
theorem s_11_10 : slice W 11 10 = true := by decide +kernel
theorem s_11_11 : slice W 11 11 = true := by decide +kernel
theorem s_11_12 : slice W 11 12 = true := by decide +kernel
theorem s_11_13 : slice W 11 13 = true := by decide +kernel
theorem s_11_14 : slice W 11 14 = true := by decide +kernel
theorem s_11_15 : slice W 11 15 = true := by decide +kernel
theorem s_11_16 : slice W 11 16 = true := by decide +kernel
theorem s_11_17 : slice W 11 17 = true := by decide +kernel
theorem s_11_18 : slice W 11 18 = true := by decide +kernel
theorem s_11_19 : slice W 11 19 = true := by decide +kernel
theorem s_11_20 : slice W 11 20 = true := by decide +kernel
theorem s_11_21 : slice W 11 21 = true := by decide +kernel
theorem c_11 : checkAt W 11 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 21 := hj
  match j, hj with
  | 0, _ => exact s_11_0
  | 1, _ => exact s_11_1
  | 2, _ => exact s_11_2
  | 3, _ => exact s_11_3
  | 4, _ => exact s_11_4
  | 5, _ => exact s_11_5
  | 6, _ => exact s_11_6
  | 7, _ => exact s_11_7
  | 8, _ => exact s_11_8
  | 9, _ => exact s_11_9
  | 10, _ => exact s_11_10
  | 11, _ => exact s_11_11
  | 12, _ => exact s_11_12
  | 13, _ => exact s_11_13
  | 14, _ => exact s_11_14
  | 15, _ => exact s_11_15
  | 16, _ => exact s_11_16
  | 17, _ => exact s_11_17
  | 18, _ => exact s_11_18
  | 19, _ => exact s_11_19
  | 20, _ => exact s_11_20
  | 21, _ => exact s_11_21
  | n+22, h => omega
end Tangram
