import Defs
namespace Tangram
theorem s_27_0 : slice W 27 0 = true := by decide +kernel
theorem s_27_1 : slice W 27 1 = true := by decide +kernel
theorem s_27_2 : slice W 27 2 = true := by decide +kernel
theorem s_27_3 : slice W 27 3 = true := by decide +kernel
theorem s_27_4 : slice W 27 4 = true := by decide +kernel
theorem s_27_5 : slice W 27 5 = true := by decide +kernel
theorem c_27 : checkAt W 27 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 5 := hj
  match j, hj with
  | 0, _ => exact s_27_0
  | 1, _ => exact s_27_1
  | 2, _ => exact s_27_2
  | 3, _ => exact s_27_3
  | 4, _ => exact s_27_4
  | 5, _ => exact s_27_5
  | n+6, h => omega
end Tangram
