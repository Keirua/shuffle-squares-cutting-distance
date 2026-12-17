import Queue
/-! # A potential on queues that shrinks by a constant factor per run -/
namespace Cutting

/-- The parameters: `K = T^17` is the maximal run length, `ρ = 1/(2 T^27)`, `τ = 1/T`. -/
structure Par (T ρ τ : Rat) (K : Nat) : Prop where
  hT : 1000 ≤ T
  hK : (K : Rat) = T ^ 17
  hρ : ρ * (2 * T ^ 27) = 1
  hτ : τ * T = 1

section
variable {T ρ τ : Rat} {K : Nat}

theorem pos_or (a : Rat) : 0 < a ∨ a ≤ 0 := by grind
theorem mulr {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h hc
theorem mull {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc
theorem mul2 {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (mulr h hc) (mull h' hb)
theorem mulnn {a b : Rat} (h : 0 ≤ a) (h' : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg h h'

theorem Par.pow1 (h : Par T ρ τ K) (n : Nat) : 1 ≤ T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.hT
    have := mul2 ih (show (1 : Rat) ≤ T by grind) (by decide) (by grind)
    rw [Rat.pow_succ]; grind

theorem Par.ρ0 (h : Par T ρ τ K) : 0 < ρ := by
  have h1 := h.pow1 27
  have h2 := h.hρ
  rcases pos_or (ρ) with h | h
  · exact h
  · exfalso
    have := mulr h (show (0 : Rat) ≤ 2 * T ^ 27 by grind)
    grind

theorem Par.τ0 (h : Par T ρ τ K) : 0 < τ := by
  have h2 := h.hτ
  have h3 := h.hT
  rcases pos_or (τ) with h | h
  · exact h
  · exfalso
    have := mulr h (show (0 : Rat) ≤ T by grind)
    grind

/-- Weight of a block of length `j`. -/
def pw (ρ : Rat) (K j : Nat) : Rat := (2 * (K : Rat) - ((min j K : Nat) : Rat)) * ρ

theorem min_cast (j K : Nat) : ((min j K : Nat) : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.2 (Nat.min_le_right ..)
theorem nat0 (j : Nat) : (0 : Rat) ≤ (j : Rat) := by
  have := Rat.natCast_le_natCast.2 (Nat.zero_le j); simpa using this

theorem pw_anti (h : Par T ρ τ K) {i j : Nat} (hij : i ≤ j) : pw ρ K j ≤ pw ρ K i := by
  have : ((min i K : Nat) : Rat) ≤ ((min j K : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
  exact mulr (by grind) (Rat.le_of_lt h.ρ0)

theorem pw_hi (h : Par T ρ τ K) (j : Nat) : T ^ 10 * pw ρ K j ≤ 1 := by
  have h1 := nat0 (min j K)
  have h2 := h.hρ; have h3 := h.hK
  have h4 := mulr (show 2 * (K : Rat) - ((min j K : Nat) : Rat) ≤ 2 * T ^ 17 by grind) (Rat.le_of_lt h.ρ0)
  have h5 := mull h4 (show 0 ≤ T ^ 10 by have := h.pow1 10; grind)
  unfold pw; grind

theorem pw_lo (h : Par T ρ τ K) (j : Nat) : 1 ≤ 2 * T ^ 10 * pw ρ K j := by
  have h1 := min_cast j K
  have h2 := h.hρ; have h3 := h.hK
  have h4 := mulr (show T ^ 17 ≤ 2 * (K : Rat) - ((min j K : Nat) : Rat) by grind) (Rat.le_of_lt h.ρ0)
  have h5 := mull h4 (show 0 ≤ 2 * T ^ 10 by have := h.pow1 10; grind)
  unfold pw; grind

theorem pw_pos (h : Par T ρ τ K) (j : Nat) : 0 < pw ρ K j := by
  have h1 := pw_lo h j
  rcases pos_or (pw ρ K j) with h' | h'
  · exact h'
  · have := mull h' (show 0 ≤ 2 * T ^ 10 by have := h.pow1 10; grind)
    grind

theorem pw_two (h : Par T ρ τ K) (i j : Nat) : pw ρ K i ≤ 2 * pw ρ K j := by
  have h1 := min_cast j K
  have h2 := nat0 (min i K)
  have := mulr (show 2 * (K : Rat) - ((min i K : Nat) : Rat) ≤ 2 * (2 * (K : Rat) - ((min j K : Nat) : Rat)) by grind)
    (Rat.le_of_lt h.ρ0)
  unfold pw; grind

/-- Product of the block weights. -/
def prodw (ρ : Rat) (K : Nat) : List (L × Nat) → Rat
  | [] => 1
  | p :: R => pw ρ K p.2 * prodw ρ K R

theorem prodw_pos (h : Par T ρ τ K) : ∀ R, 0 < prodw ρ K R
  | [] => by simp [prodw]; decide
  | p :: R => Rat.mul_pos (pw_pos h _) (prodw_pos h R)

/-- Weights for the distance from the next letter to the first and to the last letter of the queue. -/
def wA (T : Rat) (d : L) : Rat := if d = 0 then T ^ 18 else if d = 1 then T ^ 9 else 1
def wB (T : Rat) (d : L) : Rat := if d = 0 then T ^ 11 else if d = 1 then T ^ 5 else 1

/-- The potential of a queue when the next run has letter `x`. -/
def Ψ (T ρ : Rat) (K : Nat) (x : L) : List (L × Nat) → Rat
  | [] => T ^ 8
  | (f, j) :: R => wA T (f - x) * wB T (lastOf f R - x) * prodw ρ K ((f, j) :: R)

theorem wA1 (h : Par T ρ τ K) (d : L) : 1 ≤ wA T d := by
  have := h.pow1 18; have := h.pow1 9; unfold wA
  repeat' split
  all_goals grind
theorem wB1 (h : Par T ρ τ K) (d : L) : 1 ≤ wB T d := by
  have := h.pow1 11; have := h.pow1 5; unfold wB
  repeat' split
  all_goals grind
theorem wA_hi (h : Par T ρ τ K) (d : L) : wA T d ≤ T ^ 18 := by
  have h1 := h.pow1 18; have h2 := h.pow1 9
  have := mulr h2 (show 0 ≤ T ^ 9 by grind)
  unfold wA
  repeat' split
  all_goals grind
theorem wB_hi (h : Par T ρ τ K) (d : L) : wB T d ≤ T ^ 11 := by
  have h1 := h.pow1 11; have h2 := h.pow1 6
  have := mulr h2 (show 0 ≤ T ^ 5 by have := h.pow1 5; grind)
  unfold wB
  repeat' split
  all_goals grind
theorem wA_zero : wA T (x - x) = T ^ 18 := by simp [wA]
theorem wB_zero : wB T (x - x) = T ^ 11 := by simp [wB]
theorem wA_self (x : L) : wA T (x - (x + 1)) = 1 := by
  have : x - (x + 1) = 2 := by revert x; decide
  rw [this]; simp [wA]
theorem wB_self (x : L) : wB T (x - (x + 1)) = 1 := by
  have : x - (x + 1) = 2 := by revert x; decide
  rw [this]; simp [wB]
theorem wA_next {f x : L} (hf : f ≠ x) : wA T (f - (x + 1)) = T ^ 9 * wA T (f - x) := by
  have : (f - x = 1 ∧ f - (x + 1) = 0) ∨ (f - x = 2 ∧ f - (x + 1) = 1) := by revert f x; decide
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [wA] <;> grind
theorem wB_next (h : Par T ρ τ K) (f x : L) : wB T (f - (x + 1)) ≤ T ^ 6 * wB T (f - x) := by
  have h1 := h.pow1 17; have h2 := h.pow1 11; have h3 := h.pow1 6; have h4 := h.pow1 5
  have h5 := mulr h.hT (show 0 ≤ T ^ 5 by grind)
  have : (f - x = 0 ∧ f - (x + 1) = 2) ∨ (f - x = 1 ∧ f - (x + 1) = 0) ∨ (f - x = 2 ∧ f - (x + 1) = 1) := by
    revert f x; decide
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [wB] <;> grind

theorem Ψ_pos (h : Par T ρ τ K) (x : L) (Q : List (L × Nat)) : 0 < Ψ T ρ K x Q := by
  cases Q with
  | nil => have := h.pow1 8; show 0 < T ^ 8; grind
  | cons p R =>
    have h1 := wA1 h (p.1 - x); have h2 := wB1 h (lastOf p.1 R - x)
    exact Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (prodw_pos h _)

/-- Shape and weight of a queue after a push. -/
theorem push_spec (h : Par T ρ τ K) : ∀ (R : List (L × Nat)) (f : L) (j : Nat) (x : L) (b : Nat),
    ∃ j' R', push ((f, j) :: R) x b = (f, j') :: R' ∧ lastOf f R' = x ∧
      ((lastOf f R = x ∧ prodw ρ K ((f, j') :: R') ≤ prodw ρ K ((f, j) :: R)) ∨
       (lastOf f R ≠ x ∧ prodw ρ K ((f, j') :: R') = prodw ρ K ((f, j) :: R) * pw ρ K b))
  | [], f, j, x, b => by
    by_cases e : f = x
    · refine ⟨j + b, [], by simp [push, e], by simpa [lastOf] using e, .inl ⟨by simpa [lastOf] using e, ?_⟩⟩
      have := pw_anti h (Nat.le_add_right j b)
      simp only [prodw]; grind
    · exact ⟨j, [(x, b)], by simp [push, e], rfl, .inr ⟨by simpa [lastOf] using e, by simp only [prodw]; grind⟩⟩
  | (g, i) :: R, f, j, x, b => by
    obtain ⟨j', R', h1, h2, h3⟩ := push_spec h R g i x b
    refine ⟨j, (g, j') :: R', by show (f, j) :: push ((g, i) :: R) x b = _; rw [h1], h2, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3, mull h4 (Rat.le_of_lt (pw_pos h j))⟩
    · refine .inr ⟨h3, ?_⟩
      show pw ρ K j * prodw ρ K ((g, j') :: R') = pw ρ K j * prodw ρ K ((g, i) :: R) * pw ρ K b
      rw [h4]; grind

/-! ### Sums over run lengths `1, …, n` -/

def rs : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => rs n f + f (n + 1)

theorem rs_le {f g : Nat → Rat} : ∀ n, (∀ l, 1 ≤ l → l ≤ n → f l ≤ g l) → rs n f ≤ rs n g
  | 0, _ => Rat.le_refl
  | n + 1, h => by
    have h1 := rs_le n fun l a b => h l a (by omega)
    have h2 := h (n + 1) (by omega) (Nat.le_refl _)
    simp only [rs]; grind

theorem rs_const (c : Rat) : ∀ n : Nat, rs n (fun _ => c) = n * c
  | 0 => by simp [rs]
  | n + 1 => by simp only [rs, rs_const c n]; grind
theorem rs_add (f g : Nat → Rat) : ∀ n, rs n (fun l => f l + g l) = rs n f + rs n g
  | 0 => by simp only [rs]; grind
  | n + 1 => by simp only [rs, rs_add f g n]; grind
theorem rs_mul (c : Rat) (f : Nat → Rat) : ∀ n, rs n (fun l => c * f l) = c * rs n f
  | 0 => by simp [rs]
  | n + 1 => by simp only [rs, rs_mul c f n]; grind

theorem rs_single (c : Rat) (hc : 0 ≤ c) (j : Nat) : ∀ n, rs n (fun l => if l = j then c else 0) ≤ c ∧
    (n < j → rs n (fun l => if l = j then c else 0) = 0)
  | 0 => by simp [rs]; exact hc
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rs_single c hc j n
    simp only [rs]
    by_cases e : n + 1 = j
    · rw [h2 (by omega)]; simp only [e, ite_true]
      exact ⟨by grind, fun h => by omega⟩
    · simp only [e, ite_false]
      exact ⟨by grind, fun h => by rw [h2 (by omega)]; grind⟩

theorem rs_even (c : Rat) (hc : 0 ≤ c) : ∀ n : Nat, 2 * rs n (fun l => if l % 2 = 0 then c else 0) ≤ n * c ∧
    (n % 2 = 1 → 2 * rs n (fun l => if l % 2 = 0 then c else 0) ≤ n * c - c)
  | 0 => by simp [rs]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rs_even c hc n
    simp only [rs]
    by_cases e : (n + 1) % 2 = 0
    · have := h2 (by omega)
      simp only [e, ite_true]
      exact ⟨by grind, fun h => by omega⟩
    · simp only [e, ite_false]
      exact ⟨by grind, fun _ => by grind⟩

theorem rs_main_aux (ρ : Rat) (K j : Nat) (hj : 1 ≤ j) : ∀ n : Nat, n ≤ K → j ≤ n →
    2 * rs n (fun l => if j < l then pw ρ K (l - j) else 0)
      = (4 * (K : Rat) * ((n : Rat) - j) - ((n : Rat) - j) * ((n : Rat) - j + 1)) * ρ
  | 0, _, h => by omega
  | n + 1, h, h' => by
    by_cases e : j = n + 1
    · have : ∀ m, m ≤ n + 1 → rs m (fun l => if j < l then pw ρ K (l - j) else 0) = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [rs]; rw [ih (by omega), ite_eq_right (by omega)]; grind
      rw [this _ (Nat.le_refl _), e]; grind
    · have ih := rs_main_aux ρ K j hj n (by omega) (by omega)
      simp only [rs]
      rw [ite_eq_left (by omega)]
      have hc : ((min (n + 1 - j) K : Nat) : Rat) = (n : Rat) + 1 - j := by
        rw [Nat.min_eq_left (by omega)]
        have : ((n + 1 - j : Nat) : Rat) + (j : Rat) = (n : Rat) + 1 := by
          have : ((n + 1 - j + j : Nat) : Rat) = ((n + 1 : Nat) : Rat) := by congr 1; omega
          grind
        grind
      unfold pw at ih ⊢
      rw [hc]
      grind

theorem rs_main (h : Par T ρ τ K) {j : Nat} (hj : 1 ≤ j) :
    4 * rs K (fun l => if j < l then pw ρ K (l - j) else 0) ≤ 3 * K * pw ρ K j := by
  have hK := nat0 K
  by_cases e : j ≤ K
  · have h1 := rs_main_aux ρ K j hj K (Nat.le_refl _) e
    have h2 : (j : Rat) ≤ K := Rat.natCast_le_natCast.2 e
    have h3 : (1 : Rat) ≤ j := by simpa using Rat.natCast_le_natCast.2 hj
    have hρ := Rat.le_of_lt h.ρ0
    have h4 : 2 * (4 * (K : Rat) * ((K : Rat) - j) - ((K : Rat) - j) * ((K : Rat) - j + 1))
        ≤ 3 * K * (2 * (K : Rat) - j) := by
      have a1 : 0 ≤ (K : Rat) * j := mulnn hK (by grind)
      have a2 : 0 ≤ (j : Rat) * j := mulnn (by grind) (by grind)
      grind
    have h5 := mulr h4 hρ
    unfold pw at h1 ⊢
    rw [Nat.min_eq_left e]
    grind
  · have : ∀ m, m ≤ K → rs m (fun l => if j < l then pw ρ K (l - j) else 0) = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => simp only [rs]; rw [ih (by omega), ite_eq_right (by omega)]; grind
    rw [this K (Nat.le_refl _)]
    have := mulnn hK (Rat.le_of_lt (pw_pos h j))
    grind
end
end Cutting
