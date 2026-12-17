import Defs
namespace Tangram
theorem s_31_0 : slice W 31 0 = true := by decide +kernel
theorem s_31_1 : slice W 31 1 = true := by decide +kernel
theorem c_31 : checkAt W 31 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 1 := hj
  match j, hj with
  | 0, _ => exact s_31_0
  | 1, _ => exact s_31_1
  | n+2, h => omega
end Tangram
