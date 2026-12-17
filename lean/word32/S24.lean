import Defs
namespace Tangram
theorem s_24_0 : slice W 24 0 = true := by decide +kernel
theorem s_24_1 : slice W 24 1 = true := by decide +kernel
theorem s_24_2 : slice W 24 2 = true := by decide +kernel
theorem s_24_3 : slice W 24 3 = true := by decide +kernel
theorem s_24_4 : slice W 24 4 = true := by decide +kernel
theorem s_24_5 : slice W 24 5 = true := by decide +kernel
theorem s_24_6 : slice W 24 6 = true := by decide +kernel
theorem s_24_7 : slice W 24 7 = true := by decide +kernel
theorem s_24_8 : slice W 24 8 = true := by decide +kernel
theorem c_24 : checkAt W 24 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 8 := hj
  match j, hj with
  | 0, _ => exact s_24_0
  | 1, _ => exact s_24_1
  | 2, _ => exact s_24_2
  | 3, _ => exact s_24_3
  | 4, _ => exact s_24_4
  | 5, _ => exact s_24_5
  | 6, _ => exact s_24_6
  | 7, _ => exact s_24_7
  | 8, _ => exact s_24_8
  | n+9, h => omega
end Tangram
