import Defs
namespace Tangram
theorem s_12_0 : slice W 12 0 = true := by decide +kernel
theorem s_12_1 : slice W 12 1 = true := by decide +kernel
theorem s_12_2 : slice W 12 2 = true := by decide +kernel
theorem s_12_3 : slice W 12 3 = true := by decide +kernel
theorem s_12_4 : slice W 12 4 = true := by decide +kernel
theorem s_12_5 : slice W 12 5 = true := by decide +kernel
theorem s_12_6 : slice W 12 6 = true := by decide +kernel
theorem s_12_7 : slice W 12 7 = true := by decide +kernel
theorem s_12_8 : slice W 12 8 = true := by decide +kernel
theorem s_12_9 : slice W 12 9 = true := by decide +kernel
theorem s_12_10 : slice W 12 10 = true := by decide +kernel
theorem s_12_11 : slice W 12 11 = true := by decide +kernel
theorem s_12_12 : slice W 12 12 = true := by decide +kernel
theorem s_12_13 : slice W 12 13 = true := by decide +kernel
theorem s_12_14 : slice W 12 14 = true := by decide +kernel
theorem s_12_15 : slice W 12 15 = true := by decide +kernel
theorem s_12_16 : slice W 12 16 = true := by decide +kernel
theorem s_12_17 : slice W 12 17 = true := by decide +kernel
theorem s_12_18 : slice W 12 18 = true := by decide +kernel
theorem s_12_19 : slice W 12 19 = true := by decide +kernel
theorem s_12_20 : slice W 12 20 = true := by decide +kernel
theorem c_12 : checkAt W 12 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 20 := hj
  match j, hj with
  | 0, _ => exact s_12_0
  | 1, _ => exact s_12_1
  | 2, _ => exact s_12_2
  | 3, _ => exact s_12_3
  | 4, _ => exact s_12_4
  | 5, _ => exact s_12_5
  | 6, _ => exact s_12_6
  | 7, _ => exact s_12_7
  | 8, _ => exact s_12_8
  | 9, _ => exact s_12_9
  | 10, _ => exact s_12_10
  | 11, _ => exact s_12_11
  | 12, _ => exact s_12_12
  | 13, _ => exact s_12_13
  | 14, _ => exact s_12_14
  | 15, _ => exact s_12_15
  | 16, _ => exact s_12_16
  | 17, _ => exact s_12_17
  | 18, _ => exact s_12_18
  | 19, _ => exact s_12_19
  | 20, _ => exact s_12_20
  | n+21, h => omega
end Tangram
