import Potential
namespace Cutting
section
variable {T ρ τ : Rat} {K : Nat}

def lsum {α : Type} (l : List α) (f : α → Rat) : Rat := l.foldr (fun a s => f a + s) 0
@[simp] theorem lsum_nil {α : Type} (f : α → Rat) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons {α : Type} (a : α) (l : List α) (f : α → Rat) : lsum (a :: l) f = f a + lsum l f := rfl
theorem lsum_append {α : Type} (f : α → Rat) (l m : List α) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [List.cons_append, lsum_cons, ih]; grind
theorem lsum_map {α β : Type} (g : β → α) (f : α → Rat) (l : List β) :
    lsum (l.map g) f = lsum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem lsum_le {α : Type} {f g : α → Rat} : ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → lsum l f ≤ lsum l g
  | [], _ => Rat.le_refl
  | a :: l, h => by
    have h1 := h a (List.mem_cons_self ..)
    have h2 := lsum_le (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [lsum_cons]; grind
theorem lsum_le_const {α : Type} {f : α → Rat} {c : Rat} (hc : 0 ≤ c) {n : Nat} {l : List α}
    (hl : l.length ≤ n) (h : ∀ a ∈ l, f a ≤ c) : lsum l f ≤ n * c := by
  have : lsum l f ≤ l.length * c := by
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have h1 := h a (List.mem_cons_self ..)
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [lsum_cons, List.length_cons]; grind
  exact Rat.le_trans this (mulr (Rat.natCast_le_natCast.2 hl) hc)

/-- Total potential of the possible results of reading `x^l`. -/
def after (T ρ : Rat) (K : Nat) (x : L) (l : Nat) (Q : List (L × Nat)) : Rat :=
  lsum (Next x l Q) (Ψ T ρ K (x + 1))

/-- Value after a push. -/
theorem Ψ_push (h : Par T ρ τ K) (f : L) (j : Nat) (R : List (L × Nat)) (x : L) (b : Nat) :
    ∃ P, 0 ≤ P ∧ Ψ T ρ K (x + 1) (push ((f, j) :: R) x b) = wA T (f - (x + 1)) * P ∧
      ((lastOf f R = x ∧ P ≤ prodw ρ K ((f, j) :: R)) ∨
       (lastOf f R ≠ x ∧ P = prodw ρ K ((f, j) :: R) * pw ρ K b)) := by
  obtain ⟨j', R', h1, h2, h3⟩ := push_spec h R f j x b
  refine ⟨_, Rat.le_of_lt (prodw_pos h ((f, j') :: R')), ?_, h3⟩
  rw [h1]; show wA T _ * wB T (lastOf f R' - _) * _ = _
  rw [h2, wB_self]; grind

/-- Reading a run when the first block has another letter. -/
theorem after_push (h : Par T ρ τ K) {f x : L} (hf : f ≠ x) (j : Nat) (R : List (L × Nat)) (b : Nat) :
    Ψ T ρ K (x + 1) (push ((f, j) :: R) x b) ≤ τ * Ψ T ρ K x ((f, j) :: R) := by
  obtain ⟨P, hP, e, h3⟩ := Ψ_push h f j R x b
  rw [e, wA_next hf]
  show _ ≤ τ * (wA T (f - x) * wB T (lastOf f R - x) * prodw ρ K ((f, j) :: R))
  have hA : 0 ≤ wA T (f - x) := by have := wA1 h (f - x); grind
  have hW := Rat.le_of_lt (prodw_pos h ((f, j) :: R))
  have hB := wB1 h (lastOf f R - x)
  have hτ := h.hτ
  have hτ0 := Rat.le_of_lt h.τ0
  have hT9 : 0 ≤ T ^ 9 := by have := h.pow1 9; grind
  have key : T ^ 9 * P ≤ τ * (wB T (lastOf f R - x) * prodw ρ K ((f, j) :: R)) := by
    rcases h3 with ⟨e, h3⟩ | ⟨_, h3⟩
    · rw [e, wB_zero]
      have a1 := mull h3 hT9
      have a2 := mulr (h.pow1 1) (mulnn hT9 hW)
      have : τ * (T ^ 11 * prodw ρ K ((f, j) :: R)) = T ^ 1 * (T ^ 9 * prodw ρ K ((f, j) :: R)) := by grind
      grind
    · have a1 := mulr (pw_hi h b) (mulnn hτ0 hW)
      have a2 := mull (mulr hB hW) hτ0
      have : T ^ 9 * P = T ^ 10 * pw ρ K b * (τ * prodw ρ K ((f, j) :: R)) := by rw [h3]; grind
      grind
  have := mull key hA
  grind

/-- The first block is popped completely and `x^b` is pushed. -/
theorem after_full (h : Par T ρ τ K) {g x : L} (j i : Nat) (R : List (L × Nat)) (b : Nat) :
    pw ρ K j * Ψ T ρ K (x + 1) (push ((g, i) :: R) x b)
      ≤ Ψ T ρ K x ((x, j) :: (g, i) :: R) * (pw ρ K b + 2 * τ * pw ρ K j) := by
  obtain ⟨P, hP, e, h3⟩ := Ψ_push h g i R x b
  rw [e]
  show _ ≤ wA T (x - x) * wB T (lastOf g R - x) * (pw ρ K j * prodw ρ K ((g, i) :: R)) * _
  rw [wA_zero]
  generalize hW' : prodw ρ K ((g, i) :: R) = W at h3 ⊢
  have hW : 0 ≤ W := hW' ▸ Rat.le_of_lt (prodw_pos h _)
  have hA := wA_hi h (g - (x + 1))
  have hA0 : 0 ≤ wA T (g - (x + 1)) := by have := wA1 h (g - (x + 1)); grind
  have hB := wB1 h (lastOf g R - x)
  have hpj := Rat.le_of_lt (pw_pos h j)
  have hpb := Rat.le_of_lt (pw_pos h b)
  have hτ := h.hτ
  have hτ0 := Rat.le_of_lt h.τ0
  have h18 : 0 ≤ T ^ 18 := by have := h.pow1 18; grind
  have b1 : wA T (g - (x + 1)) * P ≤ T ^ 18 * P := mulr hA hP
  have b2 := mull b1 hpj
  have c0 := mulnn (mulnn h18 hpj) hW
  rcases h3 with ⟨e, h3⟩ | ⟨_, h3⟩
  · rw [e, wB_zero]
    have a1 := mull h3 (mulnn h18 hpj)
    have a2 := mulr (pw_lo h j) c0
    have a3 : 0 ≤ T ^ 18 * T ^ 11 * (pw ρ K j * W) * pw ρ K b :=
      mulnn (mulnn (mulnn h18 (by have := h.pow1 11; grind)) (mulnn hpj hW)) hpb
    have a4 : T ^ 18 * T ^ 11 * (pw ρ K j * W) * (2 * τ * pw ρ K j)
        = 2 * T ^ 10 * pw ρ K j * (T ^ 18 * pw ρ K j * W) := by
      have : T ^ 18 * T ^ 11 * (pw ρ K j * W) * (2 * τ * pw ρ K j)
        = (τ * T) * (2 * T ^ 10 * pw ρ K j * (T ^ 18 * pw ρ K j * W)) := by grind
      rw [this, hτ]; grind
    grind
  · have a1 := mulr hB (mulnn c0 hpb)
    have a3 : 0 ≤ wB T (lastOf g R - x) * (T ^ 18 * pw ρ K j * W) * (2 * τ * pw ρ K j) :=
      mulnn (mulnn (by grind) c0) (mulnn (mulnn (by decide) hτ0) hpj)
    rw [h3] at b2 ⊢
    grind

/-- The first block is popped completely and nothing is pushed. -/
theorem after_pop (h : Par T ρ τ K) {g x : L} (j i : Nat) (R : List (L × Nat)) :
    Ψ T ρ K (x + 1) ((g, i) :: R) ≤ 2 * τ * K * Ψ T ρ K x ((x, j) :: (g, i) :: R) := by
  show wA T (g - (x + 1)) * wB T (lastOf g R - (x + 1)) * prodw ρ K ((g, i) :: R) ≤
    2 * τ * K * (wA T (x - x) * wB T (lastOf g R - x) * (pw ρ K j * prodw ρ K ((g, i) :: R)))
  rw [wA_zero, h.hK]
  generalize hW' : prodw ρ K ((g, i) :: R) = W
  have hW : 0 ≤ W := hW' ▸ Rat.le_of_lt (prodw_pos h _)
  have hA := wA_hi h (g - (x + 1))
  have hB0 : 0 ≤ wB T (lastOf g R - (x + 1)) := by have := wB1 h (lastOf g R - (x + 1)); grind
  have hB1 : 0 ≤ wB T (lastOf g R - x) := by have := wB1 h (lastOf g R - x); grind
  have hB := wB_next h (lastOf g R) x
  have h18 : 0 ≤ T ^ 18 := by have := h.pow1 18; grind
  have h6 : 0 ≤ T ^ 6 := by have := h.pow1 6; grind
  have hτ := h.hτ
  have a1 := mulr (mul2 hA hB hB0 h18) hW
  have a2 := mulr (pw_lo h j) (mulnn (mulnn h18 (mulnn h6 hB1)) hW)
  have : 2 * τ * T ^ 17 * (T ^ 18 * wB T (lastOf g R - x) * (pw ρ K j * W))
      = (τ * T) * (2 * T ^ 10 * pw ρ K j * (T ^ 18 * (T ^ 6 * wB T (lastOf g R - x)) * W)) := by grind
  rw [this, hτ]; grind

theorem Ψ_eq (x : L) (j : Nat) (R : List (L × Nat)) :
    Ψ T ρ K x ((x, j) :: R) = T ^ 18 * wB T (lastOf x R - x) * (pw ρ K j * prodw ρ K R) := by
  show wA T (x - x) * _ * _ = _; rw [wA_zero]; rfl

/-- Part of the first block is popped and something is pushed. -/
theorem after_part (h : Par T ρ τ K) {x : L} (j j' : Nat) (R : List (L × Nat)) (b : Nat) :
    T ^ 28 * Ψ T ρ K (x + 1) (push ((x, j') :: R) x b) ≤ 2 * Ψ T ρ K x ((x, j) :: R) := by
  obtain ⟨P, hP, e, h3⟩ := Ψ_push h x j' R x b
  rw [e, wA_self, Ψ_eq]
  simp only [prodw] at h3
  generalize hW' : prodw ρ K R = W at h3 ⊢
  have hW : 0 ≤ W := hW' ▸ Rat.le_of_lt (prodw_pos h _)
  have h28 : 0 ≤ T ^ 28 := by have := h.pow1 28; grind
  have h18 : 0 ≤ T ^ 18 := by have := h.pow1 18; grind
  have hp := mulr (pw_two h j' j) hW
  have hpj := mulnn (Rat.le_of_lt (pw_pos h j)) hW
  rcases h3 with ⟨e, h3⟩ | ⟨_, h3⟩
  · rw [e, wB_zero]
    have a1 := mull (Rat.le_trans h3 hp) h28
    have a2 := mulr (h.pow1 1) (mulnn h28 hpj)
    grind
  · have hB := mulr (wB1 h (lastOf x R - x)) (mulnn h18 hpj)
    have a1 := mulr (pw_hi h b) (mulnn h18 (mulnn (Rat.le_of_lt (pw_pos h j')) hW))
    have a2 := mull hp h18
    rw [h3]; grind

/-- Part of the first block is popped and nothing is pushed. -/
theorem after_part_pop (h : Par T ρ τ K) {x : L} (j j' : Nat) (R : List (L × Nat)) :
    T ^ 12 * Ψ T ρ K (x + 1) ((x, j') :: R) ≤ 2 * Ψ T ρ K x ((x, j) :: R) := by
  rw [Ψ_eq]
  show T ^ 12 * (wA T (x - (x + 1)) * wB T (lastOf x R - (x + 1)) * (pw ρ K j' * prodw ρ K R)) ≤ _
  rw [wA_self]
  generalize hW' : prodw ρ K R = W
  have hW : 0 ≤ W := hW' ▸ Rat.le_of_lt (prodw_pos h _)
  have h12 : 0 ≤ T ^ 12 := by have := h.pow1 12; grind
  have h6 : 0 ≤ T ^ 6 := by have := h.pow1 6; grind
  have hB1 : 0 ≤ wB T (lastOf x R - x) := by have := wB1 h (lastOf x R - x); grind
  have a := mull (mul2 (wB_next h (lastOf x R) x) (mulr (pw_two h j' j) hW)
    (mulnn (Rat.le_of_lt (pw_pos h j')) hW) (mulnn h6 hB1)) h12
  grind
end
end Cutting
