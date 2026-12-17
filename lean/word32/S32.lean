import Defs
namespace Tangram
theorem s_32_0 : slice W 32 0 = true := by decide +kernel
theorem c_32 : checkAt W 32 = true := checkAt_of_slices fun j hj => by
  have hj : j ≤ 0 := hj
  match j, hj with
  | 0, _ => exact s_32_0
  | n+1, h => omega
end Tangram
