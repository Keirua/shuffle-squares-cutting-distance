import Defs
namespace Tangram
theorem s_25_0 : slice W 25 0 = true := by decide +kernel
theorem s_25_1 : slice W 25 1 = true := by decide +kernel
theorem s_25_2 : slice W 25 2 = true := by decide +kernel
theorem s_25_3 : slice W 25 3 = true := by decide +kernel
theorem s_25_4 : slice W 25 4 = true := by decide +kernel
theorem s_25_5 : slice W 25 5 = true := by decide +kernel
theorem s_25_6 : slice W 25 6 = true := by decide +kernel
theorem s_25_7 : slice W 25 7 = true := by decide +kernel
theorem c_25 : checkAt W 25 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 7 := hj
  match j, hj with
  | 0, _ => exact s_25_0
  | 1, _ => exact s_25_1
  | 2, _ => exact s_25_2
  | 3, _ => exact s_25_3
  | 4, _ => exact s_25_4
  | 5, _ => exact s_25_5
  | 6, _ => exact s_25_6
  | 7, _ => exact s_25_7
  | n+8, h => omega
end Tangram
