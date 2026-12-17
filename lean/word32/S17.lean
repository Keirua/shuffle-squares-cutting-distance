import Defs
namespace Tangram
theorem s_17_0 : slice W 17 0 = true := by decide +kernel
theorem s_17_1 : slice W 17 1 = true := by decide +kernel
theorem s_17_2 : slice W 17 2 = true := by decide +kernel
theorem s_17_3 : slice W 17 3 = true := by decide +kernel
theorem s_17_4 : slice W 17 4 = true := by decide +kernel
theorem s_17_5 : slice W 17 5 = true := by decide +kernel
theorem s_17_6 : slice W 17 6 = true := by decide +kernel
theorem s_17_7 : slice W 17 7 = true := by decide +kernel
theorem s_17_8 : slice W 17 8 = true := by decide +kernel
theorem s_17_9 : slice W 17 9 = true := by decide +kernel
theorem s_17_10 : slice W 17 10 = true := by decide +kernel
theorem s_17_11 : slice W 17 11 = true := by decide +kernel
theorem s_17_12 : slice W 17 12 = true := by decide +kernel
theorem s_17_13 : slice W 17 13 = true := by decide +kernel
theorem s_17_14 : slice W 17 14 = true := by decide +kernel
theorem s_17_15 : slice W 17 15 = true := by decide +kernel
theorem c_17 : checkAt W 17 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 15 := hj
  match j, hj with
  | 0, _ => exact s_17_0
  | 1, _ => exact s_17_1
  | 2, _ => exact s_17_2
  | 3, _ => exact s_17_3
  | 4, _ => exact s_17_4
  | 5, _ => exact s_17_5
  | 6, _ => exact s_17_6
  | 7, _ => exact s_17_7
  | 8, _ => exact s_17_8
  | 9, _ => exact s_17_9
  | 10, _ => exact s_17_10
  | 11, _ => exact s_17_11
  | 12, _ => exact s_17_12
  | 13, _ => exact s_17_13
  | 14, _ => exact s_17_14
  | 15, _ => exact s_17_15
  | n+16, h => omega
end Tangram
