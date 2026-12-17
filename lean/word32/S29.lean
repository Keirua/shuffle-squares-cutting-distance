import Defs
namespace Tangram
theorem s_29_0 : slice W 29 0 = true := by decide +kernel
theorem s_29_1 : slice W 29 1 = true := by decide +kernel
theorem s_29_2 : slice W 29 2 = true := by decide +kernel
theorem s_29_3 : slice W 29 3 = true := by decide +kernel
theorem c_29 : checkAt W 29 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 3 := hj
  match j, hj with
  | 0, _ => exact s_29_0
  | 1, _ => exact s_29_1
  | 2, _ => exact s_29_2
  | 3, _ => exact s_29_3
  | n+4, h => omega
end Tangram
