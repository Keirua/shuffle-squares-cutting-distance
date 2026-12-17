import Defs
namespace Tangram
theorem s_21_0 : slice W 21 0 = true := by decide +kernel
theorem s_21_1 : slice W 21 1 = true := by decide +kernel
theorem s_21_2 : slice W 21 2 = true := by decide +kernel
theorem s_21_3 : slice W 21 3 = true := by decide +kernel
theorem s_21_4 : slice W 21 4 = true := by decide +kernel
theorem s_21_5 : slice W 21 5 = true := by decide +kernel
theorem s_21_6 : slice W 21 6 = true := by decide +kernel
theorem s_21_7 : slice W 21 7 = true := by decide +kernel
theorem s_21_8 : slice W 21 8 = true := by decide +kernel
theorem s_21_9 : slice W 21 9 = true := by decide +kernel
theorem s_21_10 : slice W 21 10 = true := by decide +kernel
theorem s_21_11 : slice W 21 11 = true := by decide +kernel
theorem c_21 : checkAt W 21 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 11 := hj
  match j, hj with
  | 0, _ => exact s_21_0
  | 1, _ => exact s_21_1
  | 2, _ => exact s_21_2
  | 3, _ => exact s_21_3
  | 4, _ => exact s_21_4
  | 5, _ => exact s_21_5
  | 6, _ => exact s_21_6
  | 7, _ => exact s_21_7
  | 8, _ => exact s_21_8
  | 9, _ => exact s_21_9
  | 10, _ => exact s_21_10
  | 11, _ => exact s_21_11
  | n+12, h => omega
end Tangram
