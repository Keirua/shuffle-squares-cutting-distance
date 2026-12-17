import Defs
import S0
import S1
import S2
import S3
import S4
import S5
import S6
import S7
import S8
import S9
import S10
import S11
import S12
import S13
import S14
import S15
import S16
import S17
import S18
import S19
import S20
import S21
import S22
import S23
import S24
import S25
import S26
import S27
import S28
import S29
import S30
import S31
import S32
namespace Tangram

theorem W_tangram : IsTangram W := by intro x; cases x <;> decide

theorem all_cuts : ∀ i, i ≤ W.length → checkAt W i = true := fun i hi => by
  have hi : i ≤ 32 := hi
  match i, hi with
  | 0, _ => exact c_0
  | 1, _ => exact c_1
  | 2, _ => exact c_2
  | 3, _ => exact c_3
  | 4, _ => exact c_4
  | 5, _ => exact c_5
  | 6, _ => exact c_6
  | 7, _ => exact c_7
  | 8, _ => exact c_8
  | 9, _ => exact c_9
  | 10, _ => exact c_10
  | 11, _ => exact c_11
  | 12, _ => exact c_12
  | 13, _ => exact c_13
  | 14, _ => exact c_14
  | 15, _ => exact c_15
  | 16, _ => exact c_16
  | 17, _ => exact c_17
  | 18, _ => exact c_18
  | 19, _ => exact c_19
  | 20, _ => exact c_20
  | 21, _ => exact c_21
  | 22, _ => exact c_22
  | 23, _ => exact c_23
  | 24, _ => exact c_24
  | 25, _ => exact c_25
  | 26, _ => exact c_26
  | 27, _ => exact c_27
  | 28, _ => exact c_28
  | 29, _ => exact c_29
  | 30, _ => exact c_30
  | 31, _ => exact c_31
  | 32, _ => exact c_32
  | n+33, h => omega

/-- `W` is a tangram that no cutting into at most four factors turns into a shuffle square. -/
theorem W_counterexample : IsTangram W ∧ ¬ CutsTo 4 W := ⟨W_tangram, not_cuts all_cuts⟩

/-- The conjecture "every tangram over k letters can be cut into k+1 factors and reordered
into a shuffle square" fails for k = 3. -/
theorem conjecture_false_for_three : ¬ ∀ w : List L, IsTangram w → CutsTo 4 w :=
  fun h => W_counterexample.2 (h W W_counterexample.1)

#print axioms conjecture_false_for_three
end Tangram
