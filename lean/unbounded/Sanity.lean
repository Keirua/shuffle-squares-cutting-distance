import Unbounded
open Cutting
-- the definitions are not vacuous: they accept and reject what they should
example : ShuffleSquare [0,1,0,1,1,(1:Fin 5)] :=
  ⟨[0,1,1], .left _ (.left _ (.right _ (.left _ (.right _ (.right _ .nil)))))⟩
example : ReverseShuffleSquare [0,1,1,(0:Fin 5)] :=
  ⟨[0,1], .left _ (.left _ (.right _ (.right _ .nil)))⟩
example : ¬ ShuffleSquare [0,1,1,(0:Fin 5)] := by
  rintro ⟨s, h⟩
  have hl := h.length
  match s, hl with
  | [x, y], _ =>
    cases h <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;> rename_i h <;> cases h <;>
      rename_i h <;> cases h
  | [], hl => simp at hl
  | [_], hl => simp at hl
  | _ :: _ :: _ :: _, hl => simp at hl; omega
example : IsTangram [0,1,1,(0:Fin 5)] := by unfold IsTangram; decide
example : ¬ IsTangram [0,1,(1:Fin 5)] := by unfold IsTangram; decide
-- cutting 0110 into 0|1|1|0 allows the shuffle square 0011
example : CutsTo ShuffleSquare 4 [0,1,1,(0:Fin 5)] :=
  ⟨[[0],[1],[1],[0]], [[0],[0],[1],[1]], by decide, rfl, by decide,
    [0,1], .left _ (.right _ (.left _ (.right _ .nil)))⟩
#check @shuffle_unbounded
#check @reverse_unbounded
#check @no_constant_shuffle
#check @no_constant_reverse
