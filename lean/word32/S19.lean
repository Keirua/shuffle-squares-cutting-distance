import Defs
namespace Tangram
theorem s_19_0 : slice W 19 0 = true := by decide +kernel
theorem s_19_1 : slice W 19 1 = true := by decide +kernel
theorem s_19_2 : slice W 19 2 = true := by decide +kernel
theorem s_19_3 : slice W 19 3 = true := by decide +kernel
theorem s_19_4 : slice W 19 4 = true := by decide +kernel
theorem s_19_5 : slice W 19 5 = true := by decide +kernel
theorem s_19_6 : slice W 19 6 = true := by decide +kernel
theorem s_19_7 : slice W 19 7 = true := by decide +kernel
theorem s_19_8 : slice W 19 8 = true := by decide +kernel
theorem s_19_9 : slice W 19 9 = true := by decide +kernel
theorem s_19_10 : slice W 19 10 = true := by decide +kernel
theorem s_19_11 : slice W 19 11 = true := by decide +kernel
theorem s_19_12 : slice W 19 12 = true := by decide +kernel
theorem s_19_13 : slice W 19 13 = true := by decide +kernel
theorem c_19 : checkAt W 19 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 13 := hj
  match j, hj with
  | 0, _ => exact s_19_0
  | 1, _ => exact s_19_1
  | 2, _ => exact s_19_2
  | 3, _ => exact s_19_3
  | 4, _ => exact s_19_4
  | 5, _ => exact s_19_5
  | 6, _ => exact s_19_6
  | 7, _ => exact s_19_7
  | 8, _ => exact s_19_8
  | 9, _ => exact s_19_9
  | 10, _ => exact s_19_10
  | 11, _ => exact s_19_11
  | 12, _ => exact s_19_12
  | 13, _ => exact s_19_13
  | n+14, h => omega
end Tangram
