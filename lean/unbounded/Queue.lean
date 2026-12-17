import Unbounded
/-! # Reading a word run by run, with a queue stored as blocks of equal letters -/
namespace Cutting
abbrev L := Fin 3

/-- A list of blocks `(letter, length)` read as a word. -/
def runs : List (L × Nat) → List L
  | [] => []
  | p :: u => List.replicate p.2 p.1 ++ runs u

theorem runs_append (u v : List (L × Nat)) : runs (u ++ v) = runs u ++ runs v := by
  induction u with
  | nil => rfl
  | cons p u ih => simp [runs, ih]

/-- `w` can be completed when one copy is ahead of the other by `q`. -/
def Acc (q w : List L) : Prop := ∃ s, Interleave s (q ++ s) w

theorem Interleave.symm {α : Type} {s t w : List α} (h : Interleave s t w) : Interleave t s w := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right x _ ih => exact .left x ih

theorem acc_nil {q : List L} (h : Acc q []) : q = [] := by
  obtain ⟨s, h⟩ := h
  have := h.length
  simp at this; exact List.eq_nil_of_length_eq_zero (by omega)

theorem acc_step {q w : List L} {x : L} (h : Acc q (x :: w)) :
    Acc (q ++ [x]) w ∨ ∃ q', q = x :: q' ∧ Acc q' w := by
  obtain ⟨s, h⟩ := h
  generalize ht : q ++ s = t at h
  cases h with
  | left _ h => subst ht; exact .inl ⟨_, by simpa using h⟩
  | right _ h =>
    cases q with
    | nil => simp at ht; subst ht; exact .inl ⟨_, by simpa using h.symm⟩
    | cons c q => simp at ht; obtain ⟨rfl, rfl⟩ := ht; exact .inr ⟨q, rfl, s, h⟩

/-- Reading `x^l` when the queue is `x^j R x^b` and `R` starts with another letter. -/
theorem acc_run {x : L} {R w : List L} (hR : R ≠ []) (hx : ∀ r, R ≠ x :: r) :
    ∀ (l j b : Nat), Acc (List.replicate j x ++ R ++ List.replicate b x) (List.replicate l x ++ w) →
      ∃ a, a ≤ j ∧ a ≤ l ∧ Acc (List.replicate (j - a) x ++ R ++ List.replicate (b + l - a) x) w
  | 0, j, b, h => ⟨0, by omega, by omega, by simpa using h⟩
  | l + 1, j, b, h => by
    rw [List.replicate_succ, List.cons_append] at h
    rcases acc_step h with h | ⟨q', e, h⟩
    · have : List.replicate j x ++ R ++ List.replicate b x ++ [x]
          = List.replicate j x ++ R ++ List.replicate (b + 1) x := by
        rw [List.replicate_succ']; simp
      rw [this] at h
      obtain ⟨a, h1, h2, h3⟩ := acc_run hR hx l j (b + 1) h
      exact ⟨a, h1, by omega, by rw [show b + (l + 1) - a = b + 1 + l - a by omega]; exact h3⟩
    · cases j with
      | zero =>
        cases R with
        | nil => exact absurd rfl hR
        | cons c r => simp at e; exact absurd (by rw [e.1]) (hx r)
      | succ j =>
        rw [List.replicate_succ] at e
        simp at e
        subst e
        obtain ⟨a, h1, h2, h3⟩ := acc_run hR hx l j b (by simpa using h)
        refine ⟨a + 1, by omega, by omega, ?_⟩
        rw [show j + 1 - (a + 1) = j - a by omega, show b + (l + 1) - (a + 1) = b + l - a by omega]
        exact h3

/-- Reading `x^l` when the queue is `x^j`. -/
theorem acc_single {x : L} {w : List L} :
    ∀ (l j : Nat), Acc (List.replicate j x) (List.replicate l x ++ w) →
      ∃ j', (j' + j + l) % 2 = 0 ∧ j ≤ j' + l ∧ j' ≤ j + l ∧ Acc (List.replicate j' x) w
  | 0, j, h => ⟨j, by omega, by omega, by omega, by simpa using h⟩
  | l + 1, j, h => by
    rw [List.replicate_succ, List.cons_append] at h
    rcases acc_step h with h | ⟨q', e, h⟩
    · rw [← List.replicate_succ'] at h
      obtain ⟨j', h1, h2, h3, h4⟩ := acc_single l (j + 1) h
      exact ⟨j', by omega, by omega, by omega, h4⟩
    · cases j with
      | zero => simp at e
      | succ j =>
        rw [List.replicate_succ] at e
        simp at e
        subst e
        obtain ⟨j', h1, h2, h3, h4⟩ := acc_single l j h
        exact ⟨j', by omega, by omega, by omega, h4⟩

/-! ## Block queues -/

/-- Adjacent blocks have different letters and all blocks are nonempty. -/
def Good : List (L × Nat) → Prop
  | [] => True
  | [p] => 0 < p.2
  | p :: q :: R => 0 < p.2 ∧ p.1 ≠ q.1 ∧ Good (q :: R)

/-- Append `x^b`, merging with the last block if it has the same letter. -/
def push : List (L × Nat) → L → Nat → List (L × Nat)
  | [], x, b => [(x, b)]
  | [p], x, b => if p.1 = x then [(x, p.2 + b)] else [p, (x, b)]
  | p :: q :: R, x, b => p :: push (q :: R) x b

theorem runs_push : ∀ (Q : List (L × Nat)) (x : L) (b : Nat),
    runs (push Q x b) = runs Q ++ List.replicate b x
  | [], x, b => by simp [push, runs]
  | [p], x, b => by
    by_cases h : p.1 = x
    · subst h; simp [push, runs]
    · simp [push, runs, h]
  | p :: q :: R, x, b => by
    show List.replicate _ _ ++ runs (push (q :: R) x b) = _
    rw [runs_push (q :: R) x b]; simp [runs]

/-- Letter of the last block of `(f, _) :: R`. -/
def lastOf (f : L) : List (L × Nat) → L
  | [] => f
  | p :: R => lastOf p.1 R

theorem good_push : ∀ (Q : List (L × Nat)) (x : L) (b : Nat), 0 < b → Good Q → Good (push Q x b)
  | [], x, b, hb, _ => hb
  | [p], x, b, hb, h => by
    by_cases e : p.1 = x
    · simp only [push, e, ite_true, Good]; omega
    · simp only [push, e, ite_false, Good]; exact ⟨h, e, hb⟩
  | p :: q :: R, x, b, hb, h => by
    have ih := good_push (q :: R) x b hb h.2.2
    show Good (p :: push (q :: R) x b)
    have : ∃ j R', push (q :: R) x b = (q.1, j) :: R' := by
      cases R with
      | nil => 
        by_cases e : q.1 = x
        · exact ⟨q.2 + b, [], by simp [push, e]⟩
        · exact ⟨q.2, [(x, b)], by simp [push, e]⟩
      | cons r R => exact ⟨q.2, push (r :: R) x b, rfl⟩
    obtain ⟨j, R', e⟩ := this
    rw [e] at ih ⊢
    exact ⟨h.1, h.2.1, ih⟩

theorem Good.tail {p : L × Nat} {Q : List (L × Nat)} (h : Good (p :: Q)) : Good Q := by
  cases Q with
  | nil => trivial
  | cons q R => exact h.2.2

theorem Good.head {p : L × Nat} {Q : List (L × Nat)} (h : Good (p :: Q)) : 0 < p.2 := by
  cases Q with
  | nil => exact h
  | cons q R => exact h.1

theorem Good.resize {x : L} {j j' : Nat} {Q : List (L × Nat)} (h : Good ((x, j) :: Q)) (h' : 0 < j') :
    Good ((x, j') :: Q) := by
  cases Q with
  | nil => exact h'
  | cons q R => exact ⟨h', h.2⟩

theorem runs_ne {p : L × Nat} {R : List (L × Nat)} {x : L} (h : Good (p :: R)) (hx : p.1 ≠ x) :
    runs (p :: R) ≠ [] ∧ ∀ r, runs (p :: R) ≠ x :: r := by
  have := h.head
  obtain ⟨y, n⟩ := p
  cases n with
  | zero => simp at this
  | succ n => simp [runs, List.replicate_succ]; intro h; exact absurd h hx

theorem runs_eq_nil {Q : List (L × Nat)} (h : Good Q) (e : runs Q = []) : Q = [] := by
  cases Q with
  | nil => rfl
  | cons p R =>
    have := h.head
    simp [runs] at e; omega

/-- All queues that can result from reading `x^l`. -/
def Next (x : L) (l : Nat) : List (L × Nat) → List (List (L × Nat))
  | [] => (if l % 2 = 0 then [[]] else []) ++ (List.range l).map fun i => [(x, i + 1)]
  | [(f, j)] =>
    if f = x then
      [] :: (((List.range (2 * l + 1)).map fun i => j + l - i).filter (0 < ·)).map fun j' => [(x, j')]
    else [push [(f, j)] x l]
  | (f, j) :: q :: R =>
    if f = x then
      (if j < l then [push (q :: R) x (l - j)] else if l = j then [q :: R] else []) ++
      ((List.range (min j l)).map fun a => push ((x, j - a) :: q :: R) x (l - a)) ++
      (if l < j then [(x, j - l) :: q :: R] else [])
    else [push ((f, j) :: q :: R) x l]

theorem acc_next {x : L} {l : Nat} {Q : List (L × Nat)} {w : List L} (hl : 0 < l) (hQ : Good Q)
    (h : Acc (runs Q) (List.replicate l x ++ w)) :
    ∃ Q' ∈ Next x l Q, Good Q' ∧ Acc (runs Q') w := by
  match Q, hQ with
  | [], _ =>
    obtain ⟨j', h1, _, h3, h4⟩ := acc_single l 0 (by simpa [runs] using h)
    cases j' with
    | zero =>
      refine ⟨[], ?_, trivial, by simpa [runs] using h4⟩
      simp [Next]; omega
    | succ i =>
      refine ⟨[(x, i + 1)], ?_, by simp [Good], by simpa [runs] using h4⟩
      simp [Next]; omega
  | [(f, j)], hQ =>
    by_cases e : f = x
    · subst e
      obtain ⟨j', h1, h2, h3, h4⟩ := acc_single l j (by simpa [runs] using h)
      cases j' with
      | zero => exact ⟨[], by simp [Next], trivial, by simpa [runs] using h4⟩
      | succ i =>
        refine ⟨[(f, i + 1)], ?_, by simp [Good], by simpa [runs] using h4⟩
        simp only [Next, ite_true, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range]
        exact .inr ⟨i + 1, ⟨⟨j + l - (i + 1), by omega, by omega⟩, by simp⟩, rfl⟩
    · obtain ⟨n1, n2⟩ := runs_ne hQ e
      obtain ⟨a, h1, _, h3⟩ := acc_run n1 n2 l 0 0 (by simpa using h)
      refine ⟨push [(f, j)] x l, by simp [Next, e], good_push _ _ _ hl hQ, ?_⟩
      rw [runs_push]
      have : a = 0 := by omega
      subst this; simpa using h3
  | (f, j) :: q :: R, hQ =>
    by_cases e : f = x
    · subst e
      obtain ⟨n1, n2⟩ := runs_ne hQ.2.2 (Ne.symm hQ.2.1)
      obtain ⟨a, h1, h2, h3⟩ := acc_run n1 n2 l j 0 (by simpa [runs] using h)
      rw [Nat.zero_add] at h3
      by_cases ha : a = j
      · subst ha
        rw [Nat.sub_self, List.replicate_zero, List.nil_append] at h3
        by_cases hlt : a < l
        · refine ⟨push (q :: R) f (l - a), by simp [Next, hlt], good_push _ _ _ (by omega) hQ.2.2, ?_⟩
          rw [runs_push]; exact h3
        · have : l = a := by omega
          subst this
          exact ⟨q :: R, by simp [Next], hQ.2.2, by simpa using h3⟩
      · have haj : a < j := by omega
        by_cases hal : a < l
        · refine ⟨push ((f, j - a) :: q :: R) f (l - a), ?_,
            good_push _ _ _ (by omega) (hQ.resize (by omega)), ?_⟩
          · simp only [Next, ite_true, List.mem_append, List.mem_map, List.mem_range]
            exact .inl (.inr ⟨a, by omega, rfl⟩)
          · rw [runs_push]; exact h3
        · have : a = l := by omega
          subst this
          exact ⟨(f, j - a) :: q :: R, by simp [Next, haj], hQ.resize (by omega),
            by simpa [runs] using h3⟩
    · obtain ⟨n1, n2⟩ := runs_ne hQ e
      obtain ⟨a, h1, _, h3⟩ := acc_run n1 n2 l 0 0 (by simpa using h)
      refine ⟨push ((f, j) :: q :: R) x l, by simp [Next, e], good_push _ _ _ hl hQ, ?_⟩
      rw [runs_push]
      have : a = 0 := by omega
      subst this; simpa using h3
end Cutting
