/-!
# The cutting distance to (reverse) shuffle squares is unbounded over at least five letters

Core Lean 4 only (no Mathlib), no `sorry`, no `native_decide`.

Main results: `shuffle_unbounded`, `reverse_unbounded`, and their restatements
`no_constant_shuffle`, `no_constant_reverse`.
-/
namespace Cutting

/-! ## Definitions used in the statements -/

/-- `Interleave s t w`: the word `w` splits into disjoint subsequences `s` and `t`. -/
inductive Interleave {α : Type} : List α → List α → List α → Prop
  | nil : Interleave [] [] []
  | left  {s t w} (x : α) : Interleave s t w → Interleave (x :: s) t (x :: w)
  | right {s t w} (x : α) : Interleave s t w → Interleave s (x :: t) (x :: w)

/-- A shuffle square splits into two identical subsequences. -/
def ShuffleSquare {α : Type} (w : List α) : Prop := ∃ s, Interleave s s w

/-- A reverse shuffle square splits into a subsequence and its reversal. -/
def ReverseShuffleSquare {α : Type} (w : List α) : Prop := ∃ s, Interleave s s.reverse w

/-- A tangram: every letter occurs an even number of times. -/
def IsTangram {k : Nat} (w : List (Fin k)) : Prop := ∀ x, w.count x % 2 = 0

/-- `w` can be cut into at most `m` factors that can be reordered into a word with property `P`. -/
def CutsTo {α : Type} (P : List α → Prop) (m : Nat) (w : List α) : Prop :=
  ∃ ps qs : List (List α), ps.length ≤ m ∧ ps.flatten = w ∧ qs.Perm ps ∧ P qs.flatten

/-! ## Lists of all words, and the pigeonhole principle -/

section Count
variable {α β : Type}

theorem length_flatMap_const (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- All words of length `n` over the letters in `A`. -/
def words (A : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => A.flatMap fun x => (words A n).map (x :: ·)

theorem length_words (A : List α) : ∀ n, (words A n).length = A.length ^ n
  | 0 => rfl
  | n + 1 => by
    rw [words, length_flatMap_const _ _ (A.length ^ n), Nat.pow_succ, Nat.mul_comm]
    intro x _; rw [List.length_map, length_words A n]

theorem mem_words {A : List α} : ∀ {w : List α}, (∀ x ∈ w, x ∈ A) → w ∈ words A w.length
  | [], _ => by simp [words]
  | x :: w, h => by
    simp only [List.length_cons, words, List.mem_flatMap, List.mem_map]
    exact ⟨x, h x (List.mem_cons_self ..), w,
      mem_words fun y hy => h y (List.mem_cons_of_mem _ hy), rfl⟩

theorem length_of_mem_words {A : List α} : ∀ {n} {w : List α}, w ∈ words A n → w.length = n
  | 0, w, h => by simp [words] at h; simp [h]
  | n + 1, w, h => by
    simp only [words, List.mem_flatMap, List.mem_map] at h
    obtain ⟨x, _, v, hv, rfl⟩ := h
    simp [length_of_mem_words hv]

theorem nodup_words {A : List α} (hA : A.Nodup) : ∀ n, (words A n).Nodup
  | 0 => by simp [words]
  | n + 1 => by
    rw [words, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro x _
      rw [List.pairwise_map]
      exact (nodup_words hA n).imp fun h e => h (List.cons.inj e).2
    · refine List.Pairwise.imp ?_ hA
      intro x y hxy a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      exact hxy (List.cons.inj e).1

theorem pigeonhole [DecidableEq α] : ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, m, hn, h => by
    have hx : x ∈ m := h x (List.mem_cons_self ..)
    have hn' := List.nodup_cons.1 hn
    have := pigeonhole (l := l) (m := m.erase x) hn'.2 fun y hy =>
      (List.mem_erase_of_ne (fun e : y = x => hn'.1 (e ▸ hy))).2 (h y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

end Count

/-! ## Interleavings are determined by a mask -/

section Mask
variable {α : Type}

def merge : List Bool → List α → List α → List α
  | true :: b, x :: s, t => x :: merge b s t
  | false :: b, s, y :: t => y :: merge b s t
  | _, _, _ => []

theorem Interleave.exists_mask {s t w : List α} (h : Interleave s t w) :
    ∃ b : List Bool, b.length = w.length ∧ merge b s t = w := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | left x _ ih => obtain ⟨b, h1, h2⟩ := ih; exact ⟨true :: b, by simp [h1], by simp [merge, h2]⟩
  | right x _ ih =>
    obtain ⟨b, h1, h2⟩ := ih
    refine ⟨false :: b, by simp [h1], ?_⟩
    simp [merge, h2]

theorem Interleave.length {s t w : List α} (h : Interleave s t w) :
    w.length = s.length + t.length := by
  induction h with
  | nil => rfl
  | left x _ ih => simp [ih]; omega
  | right x _ ih => simp [ih]; omega

theorem Interleave.append {s t w s' t' w' : List α} (h : Interleave s t w)
    (h' : Interleave s' t' w') : Interleave (s ++ s') (t ++ t') (w ++ w') := by
  induction h with
  | nil => exact h'
  | left x _ ih => exact .left x ih
  | right x _ ih => exact .right x ih

theorem Interleave.only_left : ∀ s : List α, Interleave s [] s
  | [] => .nil
  | x :: s => .left x (only_left s)

theorem Interleave.only_right : ∀ s : List α, Interleave [] s s
  | [] => .nil
  | x :: s => .right x (only_right s)

end Mask

/-! ## Each piece is a factor of the rearranged word -/

section Pieces
variable {α : Type}

/-- The word obtained by reading the factors `(start, length)` of `w` in turn. -/
def assemble (w : List α) (c : List (Nat × Nat)) : List α :=
  (c.map fun p => (w.drop p.1).take p.2).flatten

theorem factor_of_mem {q : List α} : ∀ {qs : List (List α)}, q ∈ qs → ∃ a b, qs.flatten = a ++ q ++ b
  | p :: qs, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], qs.flatten, by simp⟩
    · obtain ⟨a, b, e⟩ := factor_of_mem h
      exact ⟨p ++ a, b, by simp [e]⟩

theorem exists_code {W : List α} {N : Nat} (hN : W.length ≤ N) :
    ∀ {ps : List (List α)} {c : Nat}, ps.length ≤ c → (∀ p ∈ ps, ∃ a b, W = a ++ p ++ b) →
      ∃ cs : List (Nat × Nat), cs.length = c ∧ (∀ x ∈ cs, x.1 ≤ N ∧ x.2 ≤ N) ∧ assemble W cs = ps.flatten
  | [], c, _, _ => by
    refine ⟨List.replicate c (0, 0), by simp, ?_, ?_⟩
    · intro x hx; rw [(List.mem_replicate.1 hx).2]; simp
    · induction c with
      | zero => rfl
      | succ c ih => simp [assemble, List.replicate_succ] at ih ⊢
  | p :: ps, 0, h, _ => by simp at h
  | p :: ps, c + 1, h, hp => by
    obtain ⟨cs, h1, h2, h3⟩ := exists_code hN (ps := ps) (c := c) (by simpa using h)
      fun q hq => hp q (List.mem_cons_of_mem _ hq)
    obtain ⟨a, b, e⟩ := hp p (List.mem_cons_self ..)
    have hl : a.length + p.length + b.length = W.length := by rw [e]; simp [Nat.add_assoc]
    refine ⟨(a.length, p.length) :: cs, by simp [h1], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · constructor <;> simp only <;> omega
      · exact h2 x hx
    · have : (W.drop a.length).take p.length = p := by rw [e]; simp
      simp only [assemble, List.map_cons, List.flatten_cons] at h3 ⊢
      rw [h3, this]

end Pieces

/-! ## Completing a word to a tangram -/

section Fix
variable {k : Nat}

theorem count_le_one {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) : l.count x ≤ 1 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h' := List.nodup_cons.1 h
    rw [List.count_cons]
    by_cases e : y = x
    · subst e; simp [List.count_eq_zero_of_not_mem h'.1]
    · simp [e, ih h'.2]

theorem mem_finRange (x : Fin k) : x ∈ List.finRange k :=
  List.mem_iff_getElem.2 ⟨x.1, by simp, by simp⟩

theorem nodup_finRange (k : Nat) : (List.finRange k).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  simp at e
  omega

def fix (v : List (Fin k)) : List (Fin k) := (List.finRange k).filter fun x => v.count x % 2 == 1

theorem tangram_fix (v : List (Fin k)) : IsTangram (v ++ fix v) := by
  intro x
  rw [List.count_append]
  by_cases h : v.count x % 2 = 1
  · have h1 : (fix v).count x ≤ 1 := count_le_one ((nodup_finRange k).filter _) x
    have h2 : 0 < (fix v).count x := List.count_pos_iff.2 (by simp [fix, h, mem_finRange])
    omega
  · have : (fix v).count x = 0 := List.count_eq_zero_of_not_mem (by simp [fix, h])
    omega

theorem length_fix (v : List (Fin k)) : (fix v).length ≤ k := by
  have := List.length_filter_le (fun x => v.count x % 2 == 1) (List.finRange k)
  simpa [fix] using this

end Fix

/-! ## Arithmetic -/

theorem lt_two_pow_sq (p D : Nat) : ∃ j, p + D * j < 2 ^ j := by
  refine ⟨2 * (p + 2 * D), ?_⟩
  generalize hy : p + 2 * D = y
  have h1 : y + 1 ≤ 2 ^ y := Nat.lt_two_pow_self
  have h2 : (y + 1) * (y + 1) ≤ 2 ^ (2 * y) := by
    rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul h1 h1
  have h3 : (2 * D) * y ≤ y * y := Nat.mul_le_mul_right _ (by omega)
  have h4 : D * (2 * y) = (2 * D) * y := by rw [← Nat.mul_assoc, Nat.mul_comm D 2]
  have h5 : (y + 1) * (y + 1) = y * y + 2 * y + 1 := by
    rw [Nat.add_mul, Nat.mul_add]; omega
  omega

/-- Exponential growth beats any polynomial: `4^r * A * (2r+B)^D < 5^r` for some `r`. -/
theorem exists_large (A B D : Nat) : ∃ r, 4 ^ r * (A * (2 * r + B) ^ D) < 5 ^ r := by
  obtain ⟨j, hj⟩ := lt_two_pow_sq (A + D * (B + 4)) D
  let s := 2 ^ j
  refine ⟨4 * s, ?_⟩
  have hA : A ≤ 2 ^ A := Nat.le_of_lt Nat.lt_two_pow_self
  have hB : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
  have hbase : 2 * (4 * s) + B ≤ 2 ^ (j + 4 + B) := by
    have e1 : 2 * (4 * s) = 2 ^ (j + 3) := by
      show 2 * (4 * 2 ^ j) = _
      rw [Nat.pow_add]; omega
    have e2 : 2 ^ (j + 3) ≤ 2 ^ (j + 3 + B) := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : 2 ^ B ≤ 2 ^ (j + 3 + B) := Nat.pow_le_pow_right (by omega) (by omega)
    have e4 : 2 ^ (j + 4 + B) = 2 ^ (j + 3 + B) + 2 ^ (j + 3 + B) := by
      rw [show j + 4 + B = (j + 3 + B) + 1 by omega, Nat.pow_succ]; omega
    omega
  have hpoly : A * (2 * (4 * s) + B) ^ D ≤ 2 ^ (A + (j + 4 + B) * D) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul hA (Nat.pow_le_pow_left hbase D)
  have hexp : A + (j + 4 + B) * D < s := by
    show _ < 2 ^ j
    have : (j + 4 + B) * D = D * (B + 4) + D * j := by
      rw [Nat.mul_comm, ← Nat.mul_add]; congr 1; omega
    omega
  have hlt : A * (2 * (4 * s) + B) ^ D < 2 ^ s :=
    Nat.lt_of_le_of_lt hpoly (Nat.pow_lt_pow_right (by omega) hexp)
  calc 4 ^ (4 * s) * (A * (2 * (4 * s) + B) ^ D)
      < 4 ^ (4 * s) * 2 ^ s := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by omega))
    _ = (4 ^ 4 * 2) ^ s := by rw [Nat.pow_mul, ← Nat.mul_pow]
    _ ≤ (5 ^ 4) ^ s := Nat.pow_le_pow_left (by decide) s
    _ = 5 ^ (4 * s) := by rw [Nat.pow_mul]

/-! ## The counting argument -/

section Main
variable {k : Nat}

/-- All words that the code `(mask, u, factors)` can produce. -/
def decoded (f : List (Fin k) → List (Fin k)) (m n c : Nat) : List (List (Fin k)) :=
  (words [true, false] (2 * m)).flatMap fun b =>
    (words (List.finRange k) m).flatMap fun u =>
      (words ((List.range (2 * m + 1)).flatMap fun a => (List.range (2 * m + 1)).map fun l => (a, l)) c).map
        fun cs => (assemble (merge b u (f u)) cs).take n

theorem length_decoded (f : List (Fin k) → List (Fin k)) (m n c : Nat) :
    (decoded f m n c).length = 2 ^ (2 * m) * (k ^ m * ((2 * m + 1) * (2 * m + 1)) ^ c) := by
  have hR : ((List.range (2 * m + 1)).flatMap fun a =>
      (List.range (2 * m + 1)).map fun l => (a, l)).length = (2 * m + 1) * (2 * m + 1) := by
    rw [length_flatMap_const _ _ (2 * m + 1)]
    · simp
    · intro x _; simp
  rw [decoded, length_flatMap_const _ _ (k ^ m * ((2 * m + 1) * (2 * m + 1)) ^ c), length_words]
  · rfl
  · intro b _
    rw [length_flatMap_const _ _ (((2 * m + 1) * (2 * m + 1)) ^ c), length_words, List.length_finRange]
    intro u _
    rw [List.length_map, length_words, hR]

/-- The second copy is `f s`. Such words can be padded: this is all we need to know about `f`. -/
def Paddable (f : List (Fin k) → List (Fin k)) : Prop :=
  ∀ (s w : List (Fin k)) (i : Nat), 0 < k → Interleave s (f s) w →
    ∃ s' a b, s'.length = s.length + i ∧ Interleave s' (f s') (a ++ w ++ b)

theorem unbounded (hk : 5 ≤ k) (f : List (Fin k) → List (Fin k)) (hf : Paddable f)
    (hlen : ∀ s, (f s).length = s.length) (c : Nat) :
    ∃ w : List (Fin k), IsTangram w ∧ ¬ CutsTo (fun w => ∃ s, Interleave s (f s) w) c w := by
  apply Classical.byContradiction
  intro hno
  have all : ∀ w : List (Fin k), IsTangram w → CutsTo (fun w => ∃ s, Interleave s (f s) w) c w :=
    fun w hw => Classical.byContradiction fun h => hno ⟨w, hw, h⟩
  obtain ⟨r, hr⟩ := exists_large ((4 * k) ^ k) (2 * k + 1) (2 * c)
  -- every word of length `2r` has a code
  have hsub : ∀ v ∈ words (List.finRange k) (2 * r), v ∈ decoded f (r + k) (2 * r) c := by
    intro v hv
    have hvl := length_of_mem_words hv
    obtain ⟨ps, qs, hc, e, hp, s, hs⟩ := all _ (tangram_fix v)
    have hWl : qs.flatten.length = (v ++ fix v).length := by rw [← e]; exact hp.flatten.length_eq
    have hfix := length_fix v
    have hsl := hs.length
    rw [hlen, hWl, List.length_append, hvl] at hsl
    obtain ⟨s', a, b, hs', hI⟩ := hf s _ (r + k - s.length) (by omega) hs
    have hs'm : s'.length = r + k := by omega
    have hIl := hI.length
    rw [hlen, hs'm] at hIl
    obtain ⟨mask, hm1, hm2⟩ := hI.exists_mask
    obtain ⟨cs, h1, h2, h3⟩ := exists_code (W := a ++ qs.flatten ++ b) (N := 2 * (r + k))
      (by omega) hc (by
        intro p hpm
        obtain ⟨x, y, hxy⟩ := factor_of_mem (hp.mem_iff.2 hpm)
        exact ⟨a ++ x, y ++ b, by rw [hxy]; simp⟩)
    simp only [decoded, List.mem_flatMap, List.mem_map]
    refine ⟨mask, ?_, s', ?_, cs, ?_, ?_⟩
    · have : mask.length = 2 * (r + k) := by omega
      rw [← this]; exact mem_words fun x _ => by cases x <;> simp
    · rw [← hs'm]; exact mem_words fun x _ => mem_finRange x
    · rw [← h1]
      refine mem_words fun x hx => ?_
      have := h2 x hx
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨x.1, by omega, x.2, by omega, rfl⟩
    · rw [hm2, h3, e, ← hvl]; simp
  have hcount := pigeonhole (nodup_words (nodup_finRange k) (2 * r)) hsub
  rw [length_words, List.length_finRange, length_decoded] at hcount
  -- compare the two counts
  have e1 : (2 * (r + k) + 1) = 2 * r + (2 * k + 1) := by omega
  have e2 : ((2 * (r + k) + 1) * (2 * (r + k) + 1)) ^ c = (2 * r + (2 * k + 1)) ^ (2 * c) := by
    rw [e1, Nat.pow_mul, Nat.pow_two]
  have e3 : 2 ^ (2 * (r + k)) = 4 ^ r * 4 ^ k := by rw [Nat.pow_mul, Nat.pow_add]
  rw [e2, e3, Nat.pow_add k r k] at hcount
  have hpos : 0 < k ^ r := Nat.pow_pos (by omega)
  have e4 : k ^ (2 * r) = k ^ r * k ^ r := by rw [Nat.two_mul, Nat.pow_add]
  have e5 : 4 ^ r * 4 ^ k * (k ^ r * k ^ k * (2 * r + (2 * k + 1)) ^ (2 * c))
      = k ^ r * (4 ^ r * ((4 * k) ^ k * (2 * r + (2 * k + 1)) ^ (2 * c))) := by
    rw [Nat.mul_pow]; ac_rfl
  rw [e4, e5] at hcount
  have h6 := Nat.le_of_mul_le_mul_left hcount hpos
  have h7 : 5 ^ r ≤ k ^ r := Nat.pow_le_pow_left hk r
  omega

end Main

/-! ## Main theorems -/

/-- For every alphabet with at least five letters and every `c`, some tangram cannot be cut into at
most `c` factors that can be reordered into a shuffle square. -/
theorem shuffle_unbounded {k : Nat} (hk : 5 ≤ k) (c : Nat) :
    ∃ w : List (Fin k), IsTangram w ∧ ¬ CutsTo ShuffleSquare c w := by
  refine unbounded hk id ?_ (fun _ => rfl) c
  intro s w i h0 h
  have hr := (Interleave.only_left (List.replicate i (⟨0, h0⟩ : Fin k))).append
    (Interleave.only_right (List.replicate i (⟨0, h0⟩ : Fin k)))
  exact ⟨s ++ List.replicate i ⟨0, h0⟩, [], _, by simp, by simpa using h.append hr⟩

/-- The same for reverse shuffle squares. -/
theorem reverse_unbounded {k : Nat} (hk : 5 ≤ k) (c : Nat) :
    ∃ w : List (Fin k), IsTangram w ∧ ¬ CutsTo ReverseShuffleSquare c w := by
  refine unbounded hk List.reverse ?_ (fun _ => by simp) c
  intro s w i h0 h
  have h1 := Interleave.only_right (List.replicate i (⟨0, h0⟩ : Fin k))
  have h2 := Interleave.only_left (List.replicate i (⟨0, h0⟩ : Fin k))
  exact ⟨s ++ List.replicate i ⟨0, h0⟩, List.replicate i ⟨0, h0⟩, List.replicate i ⟨0, h0⟩,
    by simp, by simpa using (h1.append h).append h2⟩

/-- Conjecture 3 of Grytczuk–Pawlik–Pleszczyński (Symmetry 15 (2023), 1982) fails for all `k ≥ 5`. -/
theorem no_constant_shuffle {k : Nat} (hk : 5 ≤ k) :
    ¬ ∃ c, ∀ w : List (Fin k), IsTangram w → CutsTo ShuffleSquare c w := fun ⟨c, h⟩ =>
  let ⟨w, hw, hn⟩ := shuffle_unbounded hk c
  hn (h w hw)

/-- Conjecture 5 of the same paper fails for all `k ≥ 5`. -/
theorem no_constant_reverse {k : Nat} (hk : 5 ≤ k) :
    ¬ ∃ c, ∀ w : List (Fin k), IsTangram w → CutsTo ReverseShuffleSquare c w := fun ⟨c, h⟩ =>
  let ⟨w, hw, hn⟩ := reverse_unbounded hk c
  hn (h w hw)

end Cutting

#print axioms Cutting.no_constant_shuffle
#print axioms Cutting.no_constant_reverse
