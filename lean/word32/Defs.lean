/-! A counterexample (length 32) to the cutting conjecture for ternary tangrams. Core Lean only. -/
namespace Tangram

inductive L | a | b | c
deriving DecidableEq, Repr

/-- `Interleave s t w`: the word `w` splits into disjoint subsequences `s` and `t`. -/
inductive Interleave : List L → List L → List L → Prop
  | nil : Interleave [] [] []
  | left  {s t w} (x : L) : Interleave s t w → Interleave (x :: s) t (x :: w)
  | right {s t w} (x : L) : Interleave s t w → Interleave s (x :: t) (x :: w)

/-- A shuffle square splits into two identical disjoint subsequences. -/
def ShuffleSquare (w : List L) : Prop := ∃ s, Interleave s s w

/-- A tangram: every letter occurs an even number of times. -/
def IsTangram (w : List L) : Prop := ∀ x : L, w.count x % 2 = 0

/-- `w` can be cut into at most `m` factors that can be reordered into a shuffle square. -/
def CutsTo (m : Nat) (w : List L) : Prop :=
  ∃ ps qs : List (List L), ps.length ≤ m ∧ ps.flatten = w ∧ qs.Perm ps ∧ ShuffleSquare qs.flatten

theorem Interleave.symm {s t w} (h : Interleave s t w) : Interleave t s w := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .right x ih
  | right x _ ih => exact .left x ih

def eqb : L → L → Bool
  | .a, .a => true | .b, .b => true | .c, .c => true | _, _ => false

theorem eqb_self (x : L) : eqb x x = true := by cases x <;> rfl

/-- `sub q w`: `q` is a subsequence of `w` (greedy test). -/
def sub : List L → List L → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: q, y :: w => cond (eqb x y) (sub q w) (sub (x :: q) w)

/-- Search with `q` = the part by which one copy is ahead of the other. -/
def chk : List L → List L → Bool
  | [], [] => true
  | _ :: _, [] => false
  | [], x :: w => chk [x] w
  | y :: q, x :: w =>
    cond (sub (y :: q) (x :: w))
      (cond (eqb y x) (cond (chk q w) true (chk (y :: q ++ [x]) w)) (chk (y :: q ++ [x]) w))
      false

theorem sub_tail : ∀ {q w x}, sub (x :: q) w = true → sub q w = true
  | [], _, _, _ => by simp [sub]
  | z :: q, [], _, h => by simp [sub] at h
  | z :: q, y :: w, x, h => by
    unfold sub at h
    cases hx : eqb x y <;> simp [hx] at h
    · have := sub_tail h
      unfold sub
      cases hz : eqb z y <;> simp
      · exact this
      · exact sub_tail this
    · unfold sub
      cases hz : eqb z y <;> simp
      · exact h
      · exact sub_tail h

theorem sub_cons {q w} (y : L) (h : sub q w = true) : sub q (y :: w) = true := by
  cases q with
  | nil => simp [sub]
  | cons x q =>
    unfold sub
    cases hx : eqb x y <;> simp
    · exact h
    · exact sub_tail h

theorem sub_of_interleave {s t w} (h : Interleave s t w) :
    ∀ q r, t = q ++ r → sub q w = true := by
  induction h with
  | nil => intro q r e; cases q <;> simp_all [sub]
  | left x _ ih => intro q r e; exact sub_cons x (ih q r e)
  | right x _ ih =>
    intro q r e
    cases q with
    | nil => simp [sub]
    | cons z q =>
      simp at e
      obtain ⟨rfl, e⟩ := e
      simp [sub, eqb_self, ih q r e]

theorem chk_complete : ∀ (w q s : List L), Interleave s (q ++ s) w → chk q w = true
  | [], q, s, h => by
    generalize ht : q ++ s = t at h
    cases h
    simp at ht
    simp [ht, chk]
  | x :: w, [], s, h => by
    simp only [List.nil_append] at h
    unfold chk
    cases h with
    | left _ h => exact chk_complete w [x] _ (by simpa using h)
    | right _ h => exact chk_complete w [x] _ (by simpa using h.symm)
  | x :: w, y :: q, s, h => by
    have hs : sub (y :: q) (x :: w) = true := sub_of_interleave h _ s rfl
    unfold chk
    rw [hs]
    generalize ht : (y :: q) ++ s = t at h
    cases h with
    | left _ h =>
      subst ht
      have := chk_complete w (y :: q ++ [x]) _ (by simpa using h)
      rw [this]
      cases eqb y x <;> cases chk q w <;> rfl
    | right _ h =>
      simp at ht
      obtain ⟨rfl, rfl⟩ := ht
      have := chk_complete w q s h
      simp [eqb_self, this]

theorem not_shuffle {w : List L} (h : chk [] w = false) : ¬ ShuffleSquare w := by
  rintro ⟨s, hs⟩
  have := chk_complete w [] s (by simpa using hs)
  simp [this] at h

/-! ### Enumerating all reorderings of at most four factors -/

def ins {α} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (ins x l).map (y :: ·)

def perms {α} : List α → List (List α)
  | [] => [[]]
  | x :: l => (perms l).flatMap (ins x)

theorem mem_ins {α} (x : α) : ∀ s t : List α, s ++ x :: t ∈ ins x (s ++ t)
  | [], [] => by simp [ins]
  | [], y :: t => by simp [ins]
  | y :: s, t => by simp [ins]; exact Or.inr (mem_ins x s t)

theorem mem_perms {α} : ∀ {l qs : List α}, qs.Perm l → qs ∈ perms l
  | [], qs, h => by simp [perms, h.eq_nil]
  | x :: l, qs, h => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.symm.subset (List.mem_cons_self ..))
    have h' : (s ++ t).Perm l := (List.perm_middle.symm.trans h).cons_inv
    simp only [perms, List.mem_flatMap]
    exact ⟨_, mem_perms h', mem_ins x s t⟩

def splits : List L → List (List L × List L)
  | [] => [([], [])]
  | x :: w => ([], x :: w) :: (splits w).map fun p => (x :: p.1, p.2)

theorem mem_splits : ∀ a r : List L, (a, r) ∈ splits (a ++ r)
  | [], [] => by simp [splits]
  | [], x :: r => by simp [splits]
  | x :: a, r => by simp [splits]; exact mem_splits a r

/-- Evaluate a word fully before passing it on (only matters for kernel speed). -/
def force : List L → (List L → Bool) → Bool
  | [], k => k []
  | x :: w, k => force w fun w' =>
    match x with
    | .a => k (.a :: w') | .b => k (.b :: w') | .c => k (.c :: w')

theorem force_eq : ∀ (w : List L) (k : List L → Bool), force w k = k w
  | [], _ => rfl
  | x :: w, k => by unfold force; rw [force_eq w]; cases x <;> rfl

def checkAt (W : List L) (i : Nat) : Bool :=
  (splits (W.drop i)).all fun p => (splits p.2).all fun q =>
    (perms [W.take i, p.1, q.1, q.2]).all fun qs => !chk [] qs.flatten

/-! The same functions written directly with recursors, which the kernel reduces much faster. -/
section Fast
noncomputable def ite' (b : Bool) (t f : Bool) : Bool := Bool.rec (motive := fun _ => Bool) f t b

theorem ite'_eq (b t f : Bool) : ite' b t f = cond b t f := by cases b <;> rfl

noncomputable def eqR (x y : L) : Bool :=
  L.rec (motive := fun _ => Bool)
    (L.rec (motive := fun _ => Bool) true false false y)
    (L.rec (motive := fun _ => Bool) false true false y)
    (L.rec (motive := fun _ => Bool) false false true y) x

theorem eqR_eq (x y : L) : eqR x y = eqb x y := by cases x <;> cases y <;> rfl

noncomputable def subR (w : List L) : List L → Bool :=
  List.rec (motive := fun _ => List L → Bool)
    (fun q => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) q)
    (fun y _ ih q => List.rec (motive := fun _ => Bool) true
      (fun x q' _ => ite' (eqR x y) (ih q') (ih q)) q) w

theorem subR_eq : ∀ (w q : List L), subR w q = sub q w
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => by simp [sub]; rfl
  | y :: w, x :: q => by
    show ite' (eqR x y) (subR w q) (subR w (x :: q)) = _
    rw [subR_eq w, subR_eq w, ite'_eq, eqR_eq]; simp [sub]

noncomputable def chkR (w : List L) : List L → Bool :=
  List.rec (motive := fun _ => List L → Bool)
    (fun q => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) q)
    (fun x w ih q => List.rec (motive := fun _ => Bool) (ih [x])
      (fun y q' _ => ite' (subR (x :: w) q)
        (ite' (eqR y x) (ite' (ih q') true (ih (q ++ [x]))) (ih (q ++ [x]))) false) q) w

theorem chkR_eq : ∀ (w q : List L), chkR w q = chk q w
  | [], [] => rfl
  | [], _ :: _ => rfl
  | x :: w, [] => by
    show chkR w [x] = _
    rw [chkR_eq w]; simp [chk]
  | x :: w, y :: q => by
    show ite' (subR (x :: w) (y :: q)) (ite' (eqR y x) (ite' (chkR w q) true
      (chkR w (y :: q ++ [x]))) (chkR w (y :: q ++ [x]))) false = _
    simp only [chkR_eq w, subR_eq, ite'_eq, eqR_eq]; simp [chk]
end Fast

/-- One slice of the check: first cut at `i`, second factor of length `j`. -/
noncomputable def slice (W : List L) (i j : Nat) : Bool :=
  force (W.take i) fun a => force ((W.drop i).take j) fun b => force ((W.drop i).drop j) fun r =>
    (splits r).all fun q => (perms [a, b, q.1, q.2]).all fun qs =>
      force qs.flatten fun w => !chkR w []

theorem splits_take : ∀ {w : List L} {p : List L × List L}, p ∈ splits w →
    p.1.length ≤ w.length ∧ p = (w.take p.1.length, w.drop p.1.length)
  | [], p, h => by simp [splits] at h; simp [h]
  | x :: w, p, h => by
    simp only [splits, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨p', h, rfl⟩
    · simp
    · have ⟨h1, h2⟩ := splits_take h
      refine ⟨by simpa using h1, ?_⟩
      have e1 := congrArg Prod.fst h2
      have e2 := congrArg Prod.snd h2
      simp only at e1 e2
      simp [← e1, ← e2]

theorem checkAt_of_slices {W : List L} {i : Nat}
    (H : ∀ j, j ≤ W.length - i → slice W i j = true) : checkAt W i = true := by
  unfold checkAt
  rw [List.all_eq_true]
  intro p hp
  have ⟨h1, h2⟩ := splits_take hp
  have h := H p.1.length (by simpa using h1)
  simp only [slice, force_eq, chkR_eq] at h
  have e1 := congrArg Prod.fst h2
  have e2 := congrArg Prod.snd h2
  simp only at e1 e2
  rw [← e1, ← e2] at h
  exact h

theorem four {W : List L} (H : ∀ i, i ≤ W.length → checkAt W i = true)
    {a b c d : List L} (e : a ++ (b ++ (c ++ d)) = W) {qs : List (List L)}
    (hp : qs.Perm [a, b, c, d]) : ¬ ShuffleSquare qs.flatten := by
  have h := H a.length (by rw [← e]; simp)
  have e1 : W.take a.length = a := by rw [← e]; simp
  have e2 : W.drop a.length = b ++ (c ++ d) := by rw [← e]; simp
  unfold checkAt at h
  rw [e1, e2, List.all_eq_true] at h
  have h := h _ (mem_splits b (c ++ d))
  rw [List.all_eq_true] at h
  have h := h _ (mem_splits c d)
  rw [List.all_eq_true] at h
  have h := h _ (mem_perms hp)
  exact not_shuffle (by simpa using h)

/-- Padding with empty factors changes nothing. -/
theorem pad {W : List L} (H : ∀ i, i ≤ W.length → checkAt W i = true)
    {ps qs es : List (List L)} (he : es.flatten = []) (a b c d : List L)
    (hd : ps ++ es = [a, b, c, d]) (e : ps.flatten = W) (hp : qs.Perm ps)
    (hs : ShuffleSquare qs.flatten) : False := by
  have hp' : (qs ++ es).Perm [a, b, c, d] := hd ▸ hp.append_right es
  have e' : a ++ (b ++ (c ++ d)) = W := by
    have := congrArg List.flatten hd
    simp [he, e] at this
    simpa using this.symm
  exact four H e' hp' (by simpa [he] using hs)

theorem not_cuts {W : List L} (H : ∀ i, i ≤ W.length → checkAt W i = true) : ¬ CutsTo 4 W := by
  rintro ⟨ps, qs, hl, e, hp, hs⟩
  rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, r⟩⟩⟩⟩⟩
  · exact pad H (es := [[], [], [], []]) rfl _ _ _ _ rfl e hp hs
  · exact pad H (es := [[], [], []]) rfl _ _ _ _ rfl e hp hs
  · exact pad H (es := [[], []]) rfl _ _ _ _ rfl e hp hs
  · exact pad H (es := [[]]) rfl _ _ _ _ rfl e hp hs
  · exact pad H (es := []) rfl _ _ _ _ rfl e hp hs
  · simp at hl

/-- 00211120111111022222221000001210 with 0,1,2 written a,b,c. -/
def W : List L :=
  [.a,.a,.c,.b,.b,.b,.c,.a,.b,.b,.b,.b,.b,.b,.a,.c,.c,.c,.c,.c,.c,.c,.b,.a,.a,.a,.a,.a,.b,.c,.b,.a]

end Tangram
