import Shrink
namespace Cutting
open Classical in
/-- Indicator of a proposition. -/
noncomputable def ind (p : Prop) : Rat := if p then 1 else 0

theorem fin3 : ∀ x : L, x = 0 ∨ x = 1 ∨ x = 2 := by decide
theorem rpow_add (a : Rat) (m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by simp
  | n + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, rpow_add a m n, Rat.pow_succ]; grind

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> decide
theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

section
variable {α β : Type}
theorem lsum_flatMap (f : β → Rat) (g : α → List β) (l : List α) :
    lsum (l.flatMap g) f = lsum l fun a => lsum (g a) f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, lsum_append, ih]; rfl
theorem lsum_nn {f : α → Rat} {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lsum l f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have := h a (List.mem_cons_self ..); have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [lsum_cons]; grind
theorem lsum_mul (c : Rat) (f : α → Rat) (l : List α) : lsum l (fun a => c * f a) = c * lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind
theorem lsum_add (f g : α → Rat) (l : List α) : lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => simp; grind
  | cons a l ih => simp only [lsum_cons, ih]; grind
theorem lsum_comm (f : α → β → Rat) (l : List α) (m : List β) :
    (lsum l fun a => lsum m fun b => f a b) = lsum m fun b => lsum l fun a => f a b := by
  induction l with
  | nil => simp only [lsum_nil]; induction m with
    | nil => rfl
    | cons b m ih => simp only [lsum_cons, ← ih]; grind
  | cons a l ih => simp only [lsum_cons, ih, lsum_add]
theorem lsum_mem {f : α → Rat} {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) {a : α} (ha : a ∈ l) : f a ≤ lsum l f := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    have h1 := h b (List.mem_cons_self ..)
    have h2 : ∀ a ∈ l, 0 ≤ f a := fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [lsum_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · have := lsum_nn h2; grind
    · have := ih h2 ha; grind
theorem lsum_words (A : List α) (n : Nat) (F : List α → Rat) :
    lsum (words A (n + 1)) F = lsum A fun a => lsum (words A n) fun w => F (a :: w) := by
  rw [words, lsum_flatMap]; congr 1; funext a; rw [lsum_map]
end

/-- The possible runs: a letter and a length in `1, …, K`. -/
def units (K : Nat) : List (L × Nat) :=
  (List.finRange 3).flatMap fun y => (List.range K).map fun i => (y, i + 1)

theorem mem_units {K : Nat} {p : L × Nat} : p ∈ units K ↔ 1 ≤ p.2 ∧ p.2 ≤ K := by
  obtain ⟨y, l⟩ := p
  simp only [units, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, i, h, _, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨y, mem_finRange y, l - 1, by omega, rfl, by omega⟩

theorem lsum_range (g : Nat → Rat) : ∀ K, lsum ((List.range K).map fun i => i + 1) g = rs K g
  | 0 => rfl
  | K + 1 => by
    rw [List.range_succ, List.map_append, lsum_append, lsum_range g K]
    simp only [List.map_cons, List.map_nil, lsum_cons, lsum_nil, rs]; grind

theorem lsum_units (K : Nat) (f : L × Nat → Rat) :
    lsum (units K) f = lsum (List.finRange 3) fun y => rs K fun l => f (y, l) := by
  rw [units, lsum_flatMap]; congr 1; funext y
  rw [← lsum_range, lsum_map, lsum_map]

/-- Number of places where the letters do not follow the cyclic pattern, if `x` is expected first. -/
def J (x : L) : List (L × Nat) → Nat
  | [] => 0
  | p :: u => (if p.1 = x then 0 else 1) + J (p.1 + 1) u

section
variable {T ρ τ : Rat} {K : Nat}

theorem Ψ_change (h : Par T ρ τ K) (x y : L) (Q : List (L × Nat)) :
    τ ^ 29 * Ψ T ρ K y Q ≤ Ψ T ρ K x Q := by
  have hτ0 := Rat.le_of_lt h.τ0
  have e : τ ^ 29 * T ^ 29 = 1 := by rw [← rmul_pow, h.hτ]; grind
  have h29 : 0 ≤ τ ^ 29 := Rat.pow_nonneg hτ0
  cases Q with
  | nil =>
    show τ ^ 29 * T ^ 8 ≤ T ^ 8
    have a0 := h.pow1 8
    have a := mull (h.pow1 21) (mulnn h29 (show 0 ≤ T ^ 8 by grind))
    have a' : τ ^ 29 * T ^ 8 * T ^ 21 = τ ^ 29 * T ^ 29 := by grind
    rw [a', e] at a; grind
  | cons p R =>
    show τ ^ 29 * (wA T (p.1 - y) * wB T (lastOf p.1 R - y) * prodw ρ K (p :: R)) ≤
      wA T (p.1 - x) * wB T (lastOf p.1 R - x) * prodw ρ K (p :: R)
    have hW := Rat.le_of_lt (prodw_pos h (p :: R))
    have h18 : 0 ≤ T ^ 18 := by have := h.pow1 18; grind
    have hb0 : 0 ≤ wB T (lastOf p.1 R - y) := by have := wB1 h (lastOf p.1 R - y); grind
    have a1 := mulr (mul2 (wA_hi h (p.1 - y)) (wB_hi h (lastOf p.1 R - y)) hb0 h18) hW
    have a2 := mull a1 h29
    have ha := wA1 h (p.1 - x)
    have a3 := mulr (mul2 ha (wB1 h (lastOf p.1 R - x)) (by decide) (by grind)) hW
    have a4 : τ ^ 29 * (T ^ 18 * T ^ 11 * prodw ρ K (p :: R)) = (τ ^ 29 * T ^ 29) * prodw ρ K (p :: R) := by grind
    rw [a4, e] at a2
    grind

/-- Weighted number of words with `n` runs that can be read from the queue `Q`. -/
noncomputable def S (z : Rat) (K n : Nat) (x : L) (Q : List (L × Nat)) : Rat :=
  lsum (words (units K) n) fun u => z ^ J x u * ind (Acc (runs Q) (runs u))

theorem ind_acc {x : L} {l : Nat} (hl : 0 < l) {Q : List (L × Nat)} (hQ : Good Q) (w : List L) :
    ind (Acc (runs Q) (List.replicate l x ++ w)) ≤
      lsum (Next x l Q) fun Q' => ind (Good Q' ∧ Acc (runs Q') w) := by
  by_cases h : Acc (runs Q) (List.replicate l x ++ w)
  · obtain ⟨Q', h1, h2, h3⟩ := acc_next hl hQ h
    have := lsum_mem (f := fun Q' => ind (Good Q' ∧ Acc (runs Q') w)) (fun _ _ => ind_nn _) h1
    simp only [ind_true (show Good Q' ∧ Acc (runs Q') w from ⟨h2, h3⟩)] at this
    rw [ind_true h]; exact this
  · rw [ind_false h]; exact lsum_nn fun _ _ => ind_nn _

theorem S_bound (h : Par T ρ τ K) {z : Rat} (hz : z = τ ^ 29 * (1 / 20)) : ∀ (n : Nat) (x : L) (Q : List (L × Nat)),
    Good Q → S z K n x Q ≤ (9 / 10 * K) ^ n * Ψ T ρ K x Q
  | 0, x, Q, hQ => by
    show z ^ 0 * ind (Acc (runs Q) []) + 0 ≤ _
    by_cases e : Acc (runs Q) []
    · have := runs_eq_nil hQ (acc_nil e); subst this
      rw [ind_true e]
      show _ ≤ _ * T ^ 8
      have := h.pow1 8; grind
    · rw [ind_false e]; have := Ψ_pos h x Q; grind
  | n + 1, x, Q, hQ => by
    have hz0 : 0 ≤ z := by rw [hz]; exact mulnn (Rat.pow_nonneg (Rat.le_of_lt h.τ0)) (by grind)
    have hΛ : 0 ≤ (9 / 10 * (K : Rat)) ^ n := Rat.pow_nonneg (by have := nat0 K; grind)
    have hK0 := nat0 K
    have hΨ := Rat.le_of_lt (Ψ_pos h x Q)
    -- one run
    have step : ∀ (y : L) (l : Nat), 1 ≤ l → l ≤ K →
        (lsum (words (units K) n) fun u => z ^ J x ((y, l) :: u) * ind (Acc (runs Q) (runs ((y, l) :: u)))) ≤
          (z ^ (if y = x then 0 else 1) * (9 / 10 * (K : Rat)) ^ n) * after T ρ K y l Q := by
      intro y l hl _
      have a1 : (lsum (words (units K) n) fun u => z ^ J x ((y, l) :: u) * ind (Acc (runs Q) (runs ((y, l) :: u))))
          ≤ lsum (words (units K) n) fun u => lsum (Next y l Q) fun Q' =>
              z ^ (if y = x then 0 else 1) * (z ^ J (y + 1) u * ind (Good Q' ∧ Acc (runs Q') (runs u))) := by
        refine lsum_le fun u _ => ?_
        have b := mull (ind_acc hl hQ (runs u) (x := y)) (Rat.pow_nonneg hz0 : 0 ≤ z ^ J x ((y, l) :: u))
        refine Rat.le_trans b ?_
        rw [← lsum_mul]
        refine lsum_le fun Q' _ => ?_
        show z ^ ((if y = x then 0 else 1) + J (y + 1) u) * _ ≤ _
        rw [rpow_add]; grind
      refine Rat.le_trans a1 ?_
      rw [lsum_comm, after, ← lsum_mul]
      refine lsum_le fun Q' _ => ?_
      rw [lsum_mul]
      have hp : 0 ≤ z ^ (if y = x then 0 else 1) := Rat.pow_nonneg hz0
      have a2 : (lsum (words (units K) n) fun u => z ^ J (y + 1) u * ind (Good Q' ∧ Acc (runs Q') (runs u)))
          ≤ (9 / 10 * (K : Rat)) ^ n * Ψ T ρ K (y + 1) Q' := by
        by_cases hg : Good Q'
        · have e : ∀ u, ind (Good Q' ∧ Acc (runs Q') (runs u)) = ind (Acc (runs Q') (runs u)) := by
            intro u; rw [show (Good Q' ∧ Acc (runs Q') (runs u)) = Acc (runs Q') (runs u) from propext ⟨fun c => c.2, fun c => ⟨hg, c⟩⟩]
          simp only [e]
          exact S_bound h hz n (y + 1) Q' hg
        · have e : ∀ u, ind (Good Q' ∧ Acc (runs Q') (runs u)) = 0 := fun u => ind_false fun c => hg c.1
          simp only [e]
          have := mulnn hΛ (Rat.le_of_lt (Ψ_pos h (y + 1) Q'))
          refine Rat.le_trans (lsum_le_const (n := (words (units K) n).length) (c := 0) Rat.le_refl (Nat.le_refl _) fun _ _ => by grind) ?_
          grind
      have := mull a2 hp
      grind
    have step2 : ∀ y : L, (rs K fun l => lsum (words (units K) n) fun u =>
        z ^ J x ((y, l) :: u) * ind (Acc (runs Q) (runs ((y, l) :: u)))) ≤
        (if y = x then 1 else 1 / 20) * ((9 / 10 * (K : Rat)) ^ n * (4 / 5 * K * Ψ T ρ K x Q)) := by
      intro y
      refine Rat.le_trans (rs_le K (step y)) ?_
      rw [rs_mul]
      have b1 := mull (shrink h y Q hQ) hΛ
      by_cases e : y = x
      · subst e; simp only [ite_true]; grind
      · simp only [e, ite_false]
        have b2 := mull (Ψ_change h x y Q) (mulnn hΛ hK0)
        have b3 := mull b1 hz0
        rw [hz] at b3 ⊢
        grind
    rw [S, lsum_words, lsum_units]
    have e3 : List.finRange 3 = [0, 1, 2] := by decide
    have f0 := step2 0; have f1 := step2 1; have f2 := step2 2
    rw [e3]
    simp only [lsum_cons, lsum_nil]
    have V := mulnn hΛ (mulnn hK0 hΨ)
    rw [Rat.pow_succ]
    have tot : (if (0 : L) = x then (1 : Rat) else 1 / 20) + (if (1 : L) = x then 1 else 1 / 20)
        + (if (2 : L) = x then 1 else 1 / 20) = 11 / 10 := by
      have := fin3 x
      rcases this with rfl | rfl | rfl <;> simp <;> grind
    generalize (if (0 : L) = x then (1 : Rat) else 1 / 20) = c0 at *
    generalize (if (1 : L) = x then (1 : Rat) else 1 / 20) = c1 at *
    generalize (if (2 : L) = x then (1 : Rat) else 1 / 20) = c2 at *
    have e5 : c0 * ((9 / 10 * (K : Rat)) ^ n * (4 / 5 * K * Ψ T ρ K x Q)) + c1 * ((9 / 10 * (K : Rat)) ^ n * (4 / 5 * K * Ψ T ρ K x Q))
        + c2 * ((9 / 10 * (K : Rat)) ^ n * (4 / 5 * K * Ψ T ρ K x Q))
        = (c0 + c1 + c2) * ((9 / 10 * (K : Rat)) ^ n * (4 / 5 * K * Ψ T ρ K x Q)) := by grind
    rw [tot] at e5
    grind
end
end Cutting
