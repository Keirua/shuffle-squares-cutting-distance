import Ineq
namespace Cutting
section
variable {T ρ τ : Rat} {K : Nat}

theorem rmul_pow (a b : Rat) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by simp
  | n + 1 => by rw [Rat.pow_succ, rmul_pow a b n]; grind

theorem Par.small (h : Par T ρ τ K) : 1000 * τ ≤ 1 := by
  have := mull h.hT (Rat.le_of_lt h.τ0); have := h.hτ; grind

theorem Par.K1 (h : Par T ρ τ K) : 1 ≤ (K : Rat) := by rw [h.hK]; exact h.pow1 17

/-- Summing over the length of the next run, the potential shrinks: the factor is `4/5` of `K`. -/
theorem shrink (h : Par T ρ τ K) (x : L) : ∀ (Q : List (L × Nat)), Good Q →
    rs K (fun l => after T ρ K x l Q) ≤ 4 / 5 * K * Ψ T ρ K x Q := by
  intro Q hQ
  have hτ := h.hτ; have hτ0 := Rat.le_of_lt h.τ0; have hs := h.small; have hT := h.hT
  have hK0 := nat0 K; have hK := h.hK; have hK1 := h.K1
  have hΨ := Rat.le_of_lt (Ψ_pos h x Q)
  have hKΨ := mulnn hK0 hΨ
  have hKτ := mulr hs hKΨ
  match Q, hQ with
  | [], _ =>
    -- empty queue: either it stays empty (even length), or a block is created
    show _ ≤ 4 / 5 * (K : Rat) * T ^ 8
    have h8 : 0 ≤ T ^ 8 := by have := h.pow1 8; grind
    have h7 : 0 ≤ T ^ 7 := by have := h.pow1 7; grind
    have h10 : 0 < T ^ 10 := by have := h.pow1 10; grind
    have hb : ∀ l, 1 ≤ l → l ≤ K → after T ρ K x l [] ≤ (if l % 2 = 0 then T ^ 8 else 0) + T ^ 7 := by
      intro l _ hl
      simp only [after, Next, lsum_append, lsum_map]
      have a1 : lsum (if l % 2 = 0 then [[]] else []) (Ψ T ρ K (x + 1)) = if l % 2 = 0 then T ^ 8 else 0 := by
        split
        · show T ^ 8 + 0 = _; grind
        · rfl
      have a2 : lsum (List.range l) (fun i => Ψ T ρ K (x + 1) [(x, i + 1)]) ≤ K * (τ ^ 10) := by
        refine lsum_le_const (Rat.pow_nonneg hτ0) (by simpa using hl) fun i _ => ?_
        show wA T (x - (x + 1)) * wB T (x - (x + 1)) * (pw ρ K (i + 1) * 1) ≤ _
        rw [wA_self, wB_self]
        have a3 := mulr (pw_hi h (i + 1)) (Rat.pow_nonneg (n := 10) hτ0)
        have a4 : T ^ 10 * pw ρ K (i + 1) * τ ^ 10 = (τ * T) ^ 10 * pw ρ K (i + 1) := by rw [rmul_pow]; grind
        rw [a4, hτ] at a3; grind
      have a5 : (K : Rat) * τ ^ 10 = T ^ 7 := by
        rw [hK]
        have : T ^ 17 * τ ^ 10 = T ^ 7 * (τ * T) ^ 10 := by rw [rmul_pow]; grind
        rw [this, hτ]; grind
      rw [a1]; grind
    refine Rat.le_trans (rs_le K hb) ?_
    rw [rs_add, rs_const]
    have c1 := (rs_even (T ^ 8) h8 K).1
    have c2 := mulr hT (mulnn hK0 h7)
    have c3 := mulnn hK0 h8
    grind
  | [(f, j)], hQ =>
    by_cases e : f = x
    · subst e
      -- a single block: rare, so the potential is huge
      have hp := pw_lo h j
      have hΨe : Ψ T ρ K f [(f, j)] = T ^ 18 * T ^ 11 * (pw ρ K j * 1) := by rw [Ψ_eq]; show _ * wB T (f - f) * _ = _; rw [wB_zero]; rfl
      have h19 : 0 ≤ T ^ 19 := by have := h.pow1 19; grind
      have hlow : T ^ 19 ≤ 2 * Ψ T ρ K f [(f, j)] := by
        have := mulr hp h19; rw [hΨe]; grind
      have hb : ∀ l, 1 ≤ l → l ≤ K → after T ρ K f l [(f, j)] ≤ 4 * (K : Rat) := by
        intro l _ hl
        simp only [after, Next, ite_true, lsum_cons, lsum_map]
        have a1 : Ψ T ρ K (f + 1) [] ≤ K := by
          show T ^ 8 ≤ _; rw [hK]
          have := mulr (h.pow1 9) (show 0 ≤ T ^ 8 by have := h.pow1 8; grind); grind
        have a2 : lsum (((List.range (2 * l + 1)).map fun i => j + l - i).filter (0 < ·))
            (fun j' => Ψ T ρ K (f + 1) [(f, j')]) ≤ ((2 * K + 1 : Nat) : Rat) * 1 := by
          refine lsum_le_const (by decide) ?_ fun i _ => ?_
          · refine Nat.le_trans (List.length_filter_le _ _) ?_
            simp; omega
          · show wA T (f - (f + 1)) * wB T (f - (f + 1)) * (pw ρ K i * 1) ≤ _
            rw [wA_self, wB_self]
            have b1 := pw_hi h i
            have b2 := mulr (h.pow1 10) (Rat.le_of_lt (pw_pos h i))
            grind
        have a3 : ((2 * K + 1 : Nat) : Rat) = 2 * (K : Rat) + 1 := by grind
        rw [a3] at a2; grind
      refine Rat.le_trans (rs_le K hb) ?_
      rw [rs_const]
      have c1 := mull hlow (mulnn hK0 (show (0:Rat) ≤ 2/5 by grind))
      have h17 : 0 ≤ T ^ 17 := by have := h.pow1 17; grind
      have c2 := mulr hT (mulnn (show 0 ≤ T by grind) h17)
      have c3 := mulr hT h17
      have c4 : 10 * T ^ 17 ≤ T ^ 19 := by grind
      have c5 := mull c4 hK0
      rw [hK] at c5 c1 ⊢
      grind
    · -- the run is pushed entirely
      have hb : ∀ l, 1 ≤ l → l ≤ K → after T ρ K x l [(f, j)] ≤ τ * Ψ T ρ K x [(f, j)] := by
        intro l _ _
        simp only [after, Next, e, ite_false, lsum_cons, lsum_nil]
        have := after_push h e j [] l; grind
      refine Rat.le_trans (rs_le K hb) ?_
      rw [rs_const]; grind
  | (f, j) :: (g, i) :: R, hQ =>
    by_cases e : f = x
    · subst e
      have hj := hQ.head
      generalize hΨ' : Ψ T ρ K f ((f, j) :: (g, i) :: R) = V at *
      have hpj := pw_pos h j
      have h11 : 0 ≤ τ ^ 11 := Rat.pow_nonneg hτ0
      have e28 : τ ^ 28 * T ^ 28 = 1 := by rw [← rmul_pow, hτ]; grind
      have e12 : τ ^ 12 * T ^ 12 = 1 := by rw [← rmul_pow, hτ]; grind
      have h28 : 0 ≤ τ ^ 28 := Rat.pow_nonneg hτ0
      have h12 : 0 ≤ τ ^ 12 := Rat.pow_nonneg hτ0
      -- bound for each length, multiplied by the weight of the first block
      have hb : ∀ l, 1 ≤ l → l ≤ K → pw ρ K j * after T ρ K f l ((f, j) :: (g, i) :: R) ≤
          (V * (if j < l then pw ρ K (l - j) else 0) + (if l = j then pw ρ K j * (2 * τ * K * V) else 0))
          + pw ρ K j * (V * (2 * τ + K * (2 * τ ^ 28) + 2 * τ ^ 12)) := by
        intro l _ hl
        simp only [after, Next, ite_true, lsum_append, lsum_map]
        have hpj' := Rat.le_of_lt hpj
        have b2 : lsum (List.range (min j l)) (fun a => Ψ T ρ K (f + 1) (push ((f, j - a) :: (g, i) :: R) f (l - a)))
            ≤ K * (2 * τ ^ 28 * V) := by
          refine lsum_le_const (mulnn (mulnn (by decide) h28) hΨ) (by simp; omega) fun a _ => ?_
          have := mull (after_part h j (j - a) ((g, i) :: R) (l - a) (x := f)) h28
          rw [hΨ'] at this; grind
        have b3 : lsum (if l < j then [(f, j - l) :: (g, i) :: R] else []) (Ψ T ρ K (f + 1)) ≤ 2 * τ ^ 12 * V := by
          split
          · have := mull (after_part_pop h j (j - l) ((g, i) :: R) (x := f)) h12
            rw [hΨ'] at this
            simp only [lsum_cons, lsum_nil]; grind
          · exact mulnn (mulnn (by decide) h12) hΨ
        have b1 : pw ρ K j * lsum (if j < l then [push ((g, i) :: R) f (l - j)] else if l = j then [(g, i) :: R] else [])
            (Ψ T ρ K (f + 1)) ≤ (V * (if j < l then pw ρ K (l - j) else 0) + (if l = j then pw ρ K j * (2 * τ * K * V) else 0))
              + pw ρ K j * (V * (2 * τ)) := by
          have z : 0 ≤ pw ρ K j * (V * (2 * τ)) := mulnn hpj' (mulnn hΨ (mulnn (by decide) hτ0))
          by_cases h1 : j < l
          · have := after_full h (g := g) (x := f) j i R (l - j)
            rw [hΨ'] at this
            have h2 : ¬ l = j := by omega
            simp only [h1, h2, ite_true, ite_false, lsum_cons, lsum_nil]; grind
          · by_cases h2 : l = j
            · have := mull (after_pop h (g := g) (x := f) j i R) hpj'
              rw [hΨ'] at this
              simp only [h1, h2, ite_true, ite_false, lsum_cons, lsum_nil, Nat.lt_irrefl]; grind
            · simp only [h1, h2, ite_false, lsum_nil]; grind
        have b4 := mull b2 hpj'
        have b5 := mull b3 hpj'
        grind
      have c := rs_le K hb
      rw [rs_mul, rs_add, rs_const, rs_add, rs_mul] at c
      have m1 := mull (rs_main h hj) hΨ
      have m2 := (rs_single (pw ρ K j * (2 * τ * K * V))
        (mulnn (Rat.le_of_lt hpj) (mulnn (mulnn (mulnn (by decide) hτ0) hK0) hΨ)) j K).1
      -- the small terms
      have s1 : (K : Rat) * τ ^ 28 = τ ^ 11 := by
        rw [hK]; have : T ^ 17 * τ ^ 28 = (τ * T) ^ 17 * τ ^ 11 := by rw [rmul_pow]; grind
        rw [this, hτ]; grind
      have hτ1 : τ ≤ 1 := by grind
      have pt : ∀ n, τ ^ (n + 1) ≤ τ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have := mul2 ih hτ1 hτ0 hτ0
          rw [Rat.pow_succ]; grind
      have s2 := pt 10
      have s3 := pt 11
      have hpV := mulnn (Rat.le_of_lt hpj) hKΨ
      have s4 := mulr s2 hpV
      have s5 := mulr s3 hpV
      have s6 := mulr hs hpV
      have s7 : (K : Rat) * (pw ρ K j * (V * (2 * τ + K * (2 * τ ^ 28) + 2 * τ ^ 12)))
          = 2 * (τ * (pw ρ K j * (K * V))) + 2 * (τ ^ 11 * (pw ρ K j * (K * V))) + 2 * (τ ^ 12 * (pw ρ K j * (K * V))) := by
        rw [← s1]; grind
      have fin : pw ρ K j * rs K (fun l => after T ρ K f l ((f, j) :: (g, i) :: R)) ≤ pw ρ K j * (4 / 5 * K * V) := by
        rw [s7] at c; grind
      exact Rat.le_of_mul_le_mul_left fin hpj
    · have hb : ∀ l, 1 ≤ l → l ≤ K → after T ρ K x l ((f, j) :: (g, i) :: R) ≤ τ * Ψ T ρ K x ((f, j) :: (g, i) :: R) := by
        intro l _ _
        simp only [after, Next, e, ite_false, lsum_cons, lsum_nil]
        have := after_push h e j ((g, i) :: R) l; grind
      refine Rat.le_trans (rs_le K hb) ?_
      rw [rs_const]; grind
end
end Cutting
