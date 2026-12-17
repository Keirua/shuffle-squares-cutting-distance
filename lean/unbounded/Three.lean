import Count3
/-! # Three letters: no constant number of cuts suffices -/
namespace Cutting

/-! ## Cutting a word into pieces -/

def Valid (K : Nat) (u : List (L × Nat)) : Prop := ∀ p ∈ u, p ∈ units K

/-- Junctions inside `u`. -/
def I : List (L × Nat) → Nat
  | [] => 0
  | p :: u => J (p.1 + 1) u

theorem I_le (x : L) (u : List (L × Nat)) : I u ≤ J x u := by
  cases u with
  | nil => exact Nat.le_refl _
  | cons p u => simp [I, J]
theorem J_le (x : L) (u : List (L × Nat)) : J x u ≤ I u + 1 := by
  cases u with
  | nil => simp [I, J]
  | cons p u => simp only [I, J]; split <;> omega
theorem J_length : ∀ (x : L) (u : List (L × Nat)), J x u ≤ u.length
  | _, [] => Nat.le_refl _
  | x, p :: u => by
    have := J_length (p.1 + 1) u
    simp only [J, List.length_cons]; split <;> omega
theorem J_append : ∀ (x : L) (u v : List (L × Nat)), J x (u ++ v) ≤ J x u + (I v + 1)
  | x, [], v => by have := J_le x v; simp only [List.nil_append, J]; omega
  | x, p :: u, v => by
    have := J_append (p.1 + 1) u v
    simp only [List.cons_append, J]; omega

theorem split_runs {K : Nat} : ∀ (u : List (L × Nat)) (x : L) (a b : List L), Valid K u → runs u = a ++ b →
    ∃ v w, Valid K v ∧ Valid K w ∧ a = runs v ∧ b = runs w ∧ v.length + w.length ≤ u.length + 1 ∧
      J x v ≤ J x u ∧ I w ≤ J x u
  | [], x, a, b, _, h => by
    have h : [] = a ++ b := h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact ⟨[], [], by simp [Valid], by simp [Valid], rfl, rfl, by simp, Nat.le_refl _, Nat.zero_le _⟩
  | (y, l) :: u, x, a, b, hV, h => by
    have hy := mem_units.1 (hV (y, l) (List.mem_cons_self ..))
    simp only at hy
    have hV' : Valid K u := fun p hp => hV p (List.mem_cons_of_mem _ hp)
    have h : List.replicate l y ++ runs u = a ++ b := h
    by_cases hl : l ≤ a.length
    · have e1 : a = List.replicate l y ++ a.drop l := by
        have : (a ++ b).take l = a.take l := by rw [List.take_append_of_le_length hl]
        rw [← h] at this
        simp at this
        conv => lhs; rw [← List.take_append_drop l a, ← this]
      have e2 : runs u = a.drop l ++ b := by
        rw [e1, List.append_assoc] at h; exact List.append_cancel_left h
      obtain ⟨v, w, h1, h2, h3, h4, h5, h6, h7⟩ := split_runs u (y + 1) _ _ hV' e2
      refine ⟨(y, l) :: v, w, ?_, h2, ?_, h4, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hV _ (List.mem_cons_self ..)
        · exact h1 p hp
      · rw [e1, h3]; rfl
      · simp only [J]; omega
      · simp only [J]; omega
    · have e1 : a = List.replicate a.length y := by
        have : (List.replicate l y ++ runs u).take a.length = a := by rw [h]; simp
        rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, Nat.min_eq_left (by omega)] at this
        exact this.symm
      have e2 : b = List.replicate (l - a.length) y ++ runs u := by
        have : (List.replicate l y ++ runs u).drop a.length = b := by rw [h]; simp
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate] at this
        exact this.symm
      by_cases h0 : a.length = 0
      · have : a = [] := List.eq_nil_of_length_eq_zero h0
        subst this
        refine ⟨[], (y, l) :: u, by simp [Valid], hV, rfl, ?_, by simp, Nat.zero_le _, I_le x _⟩
        show b = List.replicate l y ++ runs u
        simpa using h.symm
      · refine ⟨[(y, a.length)], (y, l - a.length) :: u, ?_, ?_, ?_, e2, by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
        · intro p hp
          rw [List.mem_singleton.1 hp]; exact mem_units.2 (by simp only; omega)
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact mem_units.2 (by simp only; omega)
          · exact hV' p hp
        · show a = List.replicate a.length y ++ []; rw [List.append_nil]; exact e1
        · simp only [J]; omega
        · simp only [I, J]; omega

theorem pieces {K j : Nat} : ∀ (ps : List (List L)) (u : List (L × Nat)), Valid K u → I u ≤ j → runs u = ps.flatten →
    ∃ vs : List (List (L × Nat)), ps = vs.map runs ∧ (∀ v ∈ vs, Valid K v ∧ I v ≤ j) ∧
      vs.flatten.length ≤ u.length + ps.length
  | [], u, _, _, _ => ⟨[], rfl, by simp, by simp⟩
  | p :: ps, u, hV, hI, h => by
    have : ∃ x, J x u = I u := by
      cases u with
      | nil => exact ⟨0, rfl⟩
      | cons q u => exact ⟨q.1, by simp [I, J]⟩
    obtain ⟨x, hx⟩ := this
    obtain ⟨v, w, h1, h2, h3, h4, h5, h6, h7⟩ := split_runs u x p ps.flatten hV (by simpa using h)
    obtain ⟨vs, g1, g2, g3⟩ := pieces (j := j) ps w h2 (by omega) h4.symm
    refine ⟨v :: vs, by simp [h3, ← g1], ?_, by simp only [List.flatten_cons, List.length_append, List.length_cons]; omega⟩
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨h1, by have := I_le x t; omega⟩
    · exact g2 t ht

theorem perm_map_inv {α β : Type} (f : α → β) {l m : List β} (h : l.Perm m) :
    ∀ vs : List α, m = vs.map f → ∃ ws : List α, l = ws.map f ∧ ws.Perm vs := by
  induction h with
  | nil => intro vs e; exact ⟨[], rfl, by cases vs with | nil => exact .nil | cons a v => simp at e⟩
  | cons x _ ih =>
    intro vs e
    cases vs with
    | nil => simp at e
    | cons a v =>
      simp at e; obtain ⟨rfl, e⟩ := e
      obtain ⟨ws, h1, h2⟩ := ih v e
      exact ⟨a :: ws, by simp [h1], h2.cons a⟩
  | swap x y l =>
    intro vs e
    match vs, e with
    | a :: b :: v, e =>
      simp at e; obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨b :: a :: v, by simp, .swap ..⟩
  | trans _ _ ih1 ih2 =>
    intro vs e
    obtain ⟨ws, h1, h2⟩ := ih2 vs e
    obtain ⟨us, h3, h4⟩ := ih1 ws h1
    exact ⟨us, h3, h4.trans h2⟩

theorem runs_flatten (vs : List (List (L × Nat))) : runs vs.flatten = (vs.map runs).flatten := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [runs_append, ih]

theorem J_flatten {j : Nat} (x : L) : ∀ vs : List (List (L × Nat)), (∀ v ∈ vs, I v ≤ j) →
    ∀ u, J x (u ++ vs.flatten) ≤ J x u + vs.length * (j + 1)
  | [], _, u => by simp
  | v :: vs, h, u => by
    have h1 := J_flatten x vs (fun w hw => h w (List.mem_cons_of_mem _ hw)) (u ++ v)
    have h2 := J_append x u v
    have h3 := h v (List.mem_cons_self ..)
    rw [List.flatten_cons, ← List.append_assoc, List.length_cons, Nat.succ_mul]; omega

theorem length_runs {K : Nat} : ∀ u : List (L × Nat), Valid K u → (runs u).length ≤ K * u.length
  | [], _ => by simp [runs]
  | p :: u, h => by
    have h1 := length_runs u fun q hq => h q (List.mem_cons_of_mem _ hq)
    have h2 := mem_units.1 (h p (List.mem_cons_self ..))
    simp only [runs, List.length_append, List.length_replicate, List.length_cons, Nat.mul_succ]; omega

/-! ## The family of words -/

/-- Runs with cyclic letters and prescribed lengths. -/
def cyc (x : L) : List Nat → List (L × Nat)
  | [] => []
  | l :: ls => (x, l) :: cyc (x + 1) ls

theorem J_cyc : ∀ (x : L) (ls : List Nat) (v : List (L × Nat)), J x (cyc x ls ++ v) ≤ v.length
  | x, [], v => J_length x v
  | x, l :: ls, v => by
    have := J_cyc (x + 1) ls v
    simpa [cyc, J] using this
theorem length_cyc : ∀ (x : L) (ls : List Nat), (cyc x ls).length = ls.length
  | _, [] => rfl
  | x, l :: ls => by simp [cyc, length_cyc]

theorem rep_inj {x : L} {A B : List L} (hA : ∀ r, A ≠ x :: r) (hB : ∀ r, B ≠ x :: r) :
    ∀ m n : Nat, List.replicate m x ++ A = List.replicate n x ++ B → m = n ∧ A = B
  | 0, 0, h => ⟨rfl, by simpa using h⟩
  | 0, n + 1, h => absurd (by simpa [List.replicate_succ] using h) (hA (List.replicate n x ++ B))
  | m + 1, 0, h => absurd (by simpa [List.replicate_succ] using h.symm) (hB (List.replicate m x ++ A))
  | m + 1, n + 1, h => by
    obtain ⟨h1, h2⟩ := rep_inj hA hB m n (by simpa [List.replicate_succ] using h)
    exact ⟨by omega, h2⟩

theorem cyc_head (x : L) (ls : List Nat) (hp : ∀ l ∈ ls, 1 ≤ l) (e : ls = [] → x = 0) (z : List L) :
    ∃ r, runs (cyc x ls) ++ 0 :: z = x :: r := by
  cases ls with
  | nil => rw [e rfl]; exact ⟨z, rfl⟩
  | cons l ls =>
    have := hp l (List.mem_cons_self ..)
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    exact ⟨_, by simp only [cyc, runs, List.replicate_succ, List.cons_append]; rfl⟩

theorem cyc_inj : ∀ (n : Nat) (x : L) (ls ms : List Nat), ls.length = n → ms.length = n →
    (x.1 + n) % 3 = 0 → (∀ l ∈ ls, 1 ≤ l) → (∀ l ∈ ms, 1 ≤ l) → ∀ y z : List L,
    runs (cyc x ls) ++ 0 :: y = runs (cyc x ms) ++ 0 :: z → ls = ms
  | 0, x, ls, ms, h1, h2, _, _, _, y, z, _ => by
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  | n + 1, x, l :: ls, m :: ms, h1, h2, h3, h4, h5, y, z, h => by
    have v1 : (x + 1).1 = (x.1 + 1) % 3 := by rw [Fin.val_add]; rfl
    have e : ((x + 1).1 + n) % 3 = 0 := by rw [v1]; omega
    have h4' : ∀ a ∈ ls, 1 ≤ a := fun a ha => h4 a (List.mem_cons_of_mem _ ha)
    have h5' : ∀ a ∈ ms, 1 ≤ a := fun a ha => h5 a (List.mem_cons_of_mem _ ha)
    have e0 : ∀ ks : List Nat, ks.length = n → ks = [] → x + 1 = 0 := by
      intro ks a b; subst b; have a : 0 = n := a; subst a; apply Fin.ext; show (x + 1).1 = 0; omega
    have h1 : ls.length = n := Nat.succ.inj h1
    have h2 : ms.length = n := Nat.succ.inj h2
    obtain ⟨r, hr⟩ := cyc_head (x + 1) ls h4' (e0 ls h1) y
    obtain ⟨s, hs⟩ := cyc_head (x + 1) ms h5' (e0 ms h2) z
    have hne : ∀ t t' : List L, (x + 1) :: t ≠ x :: t' := by
      intro t t' c
      have := (List.cons.inj c).1
      revert this; generalize x = x; revert x; decide
    simp only [cyc, runs, List.append_assoc] at h
    obtain ⟨a1, a2⟩ := rep_inj (by rw [hr]; exact hne r) (by rw [hs]; exact hne s) _ _ h
    rw [a1, cyc_inj n (x + 1) ls ms h1 h2 e h4' h5' y z a2]

/-- The tangram built from the run lengths `ls`. -/
def base (ls : List Nat) : List L := runs (cyc 0 ls) ++ [0, 0]
def tangramOf (ls : List Nat) : List L := base ls ++ fix (base ls)
def unitsOf (ls : List Nat) : List (L × Nat) := cyc 0 ls ++ (0, 2) :: (fix (base ls)).map fun y => (y, 1)

theorem runs_ones (v : List L) : runs (v.map fun y => (y, 1)) = v := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [runs, ih]
theorem runs_unitsOf (ls : List Nat) : runs (unitsOf ls) = tangramOf ls := by
  rw [unitsOf, runs_append]
  show _ ++ (List.replicate 2 0 ++ runs _) = _
  rw [runs_ones]; simp [tangramOf, base]

theorem valid_cyc {K : Nat} : ∀ (x : L) (ls : List Nat), (∀ l ∈ ls, 1 ≤ l ∧ l ≤ K) → Valid K (cyc x ls)
  | _, [], _ => by simp [Valid, cyc]
  | x, l :: ls, h => by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact mem_units.2 (h l (List.mem_cons_self ..))
    · exact valid_cyc (x + 1) ls (fun m hm => h m (List.mem_cons_of_mem _ hm)) p hp

/-! ## Counting codes -/

/-- Words with at most `N` runs and at most `j` junctions that are shuffle squares. -/
noncomputable def good (K N j : Nat) : List (List (L × Nat)) :=
  (List.range (N + 1)).flatMap fun n =>
    (words (units K) n).filter fun u => @decide (J 0 u ≤ j ∧ Acc [] (runs u)) (Classical.propDecidable _)

theorem length_as_lsum {α : Type} (l : List α) : (l.length : Rat) = lsum l fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lsum_cons, ← ih, List.length_cons]; grind
theorem lsum_filter {α : Type} (p : α → Bool) (f : α → Rat) (l : List α) :
    lsum (l.filter p) f = lsum l fun a => if p a then f a else 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih] <;> grind

theorem pow_le_one {z : Rat} (h0 : 0 ≤ z) (h1 : z ≤ 1) : ∀ n : Nat, z ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by have := mul2 (pow_le_one h0 h1 n) h1 h0 (by decide); rw [Rat.pow_succ]; grind
theorem pow_anti {z : Rat} (h0 : 0 ≤ z) (h1 : z ≤ 1) {m n : Nat} (h : m ≤ n) : z ^ n ≤ z ^ m := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [rpow_add]
  have := mull (pow_le_one h0 h1 k) (Rat.pow_nonneg h0 : 0 ≤ z ^ m); grind
theorem pow_mono {z : Rat} (h1 : 1 ≤ z) {m n : Nat} (h : m ≤ n) : z ^ m ≤ z ^ n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  have : ∀ k : Nat, 1 ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := mul2 ih h1 (by decide) (by grind); rw [Rat.pow_succ]; grind
  rw [rpow_add]
  have := mull (this k) (Rat.pow_nonneg (by grind) : 0 ≤ z ^ m); grind

theorem length_good {T ρ τ : Rat} {K : Nat} (h : Par T ρ τ K) {z : Rat} (hz : z = τ ^ 29 * (1 / 20)) (N j : Nat) :
    ((good K N j).length : Rat) * z ^ j ≤ ((N + 1 : Nat) : Rat) * ((9 / 10 * (K : Rat)) ^ N * T ^ 8) := by
  have hτ0 := Rat.le_of_lt h.τ0
  have hz0 : 0 ≤ z := by rw [hz]; exact mulnn (Rat.pow_nonneg hτ0) (by grind)
  have hz1 : z ≤ 1 := by
    have := pow_le_one hτ0 (by have := h.small; grind) 29
    rw [hz]; grind
  have hT8 : 0 ≤ T ^ 8 := by have := h.pow1 8; grind
  have hΛ : 1 ≤ 9 / 10 * (K : Rat) := by
    have := mulr (h.pow1 16) (show 0 ≤ T by have := h.hT; grind)
    have := h.hT; have := h.hK; grind
  rw [length_as_lsum, good, lsum_flatMap, Rat.mul_comm, ← lsum_mul]
  refine lsum_le_const (mulnn (Rat.pow_nonneg (by grind)) hT8) (by simp) fun n hn => ?_
  have hn : n ≤ N := by have := List.mem_range.1 hn; omega
  rw [lsum_filter, ← lsum_mul]
  have b := S_bound h hz n 0 [] trivial
  refine Rat.le_trans (Rat.le_trans (lsum_le fun u _ => ?_) b) (mulr (pow_mono hΛ hn) hT8)
  split
  · rename_i c
    have c := @of_decide_eq_true _ (Classical.propDecidable _) c
    rw [ind_true (show Acc (runs []) (runs u) from c.2)]
    have := pow_anti hz0 hz1 c.1; grind
  · have := mulnn (Rat.pow_nonneg hz0 : 0 ≤ z ^ J 0 u) (ind_nn (Acc (runs []) (runs u))); grind

def positions (B : Nat) : List (Nat × Nat) :=
  (List.range (B + 1)).flatMap fun a => (List.range (B + 1)).map fun l => (a, l)

theorem length_positions (B : Nat) : (positions B).length = (B + 1) * (B + 1) := by
  rw [positions, length_flatMap_const _ _ (B + 1)]
  · simp
  · intro x _; simp

/-- All words that arise from a shuffle square in `good` by reading `c` of its factors. -/
noncomputable def codes (K N j c : Nat) : List (List L) :=
  (good K N j).flatMap fun u => (words (positions (K * N)) c).map fun cs => assemble (runs u) cs

theorem length_codes (K N j c : Nat) :
    (codes K N j c).length = (good K N j).length * ((K * N + 1) * (K * N + 1)) ^ c := by
  rw [codes, length_flatMap_const]
  intro u _
  rw [List.length_map, length_words, length_positions]

theorem mem_codes {K c : Nat} (hK : 2 ≤ K) {ls : List Nat} (hl : ∀ l ∈ ls, 1 ≤ l ∧ l ≤ K)
    (h : CutsTo ShuffleSquare c (tangramOf ls)) :
    tangramOf ls ∈ codes K (ls.length + 4 + c) (c * 5) c := by
  obtain ⟨ps, qs, hc, e, hp, s, hs⟩ := h
  have hf := length_fix (base ls)
  have hV : Valid K (unitsOf ls) := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact valid_cyc 0 ls hl p hp
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact mem_units.2 (by simp only; omega)
      · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp
        exact mem_units.2 (by simp only; omega)
  have hJ : J 0 (unitsOf ls) ≤ 4 := by
    refine Nat.le_trans (J_cyc 0 ls _) ?_
    simp only [List.length_cons, List.length_map]; omega
  obtain ⟨vs, g1, g2, g3⟩ := pieces (K := K) (j := 4) ps (unitsOf ls) hV (Nat.le_trans (I_le 0 _) hJ)
    (by rw [runs_unitsOf, e])
  obtain ⟨ws, k1, k2⟩ := perm_map_inv runs hp vs g1
  have hW : qs.flatten = runs ws.flatten := by rw [runs_flatten, k1]
  have hlen : ws.flatten.length ≤ ls.length + 4 + c := by
    have a : ws.flatten.length = vs.flatten.length := k2.flatten.length_eq
    have b : (unitsOf ls).length ≤ ls.length + 4 := by
      simp only [unitsOf, List.length_append, length_cyc, List.length_cons, List.length_map]; omega
    omega
  have hVw : Valid K ws.flatten := by
    intro p hp
    obtain ⟨v, hv, hpv⟩ := List.mem_flatten.1 hp
    exact (g2 v (k2.mem_iff.1 hv)).1 p hpv
  have hJw : J 0 ws.flatten ≤ c * 5 := by
    have a := J_flatten (j := 4) 0 ws (fun v hv => (g2 v (k2.mem_iff.1 hv)).2) []
    have b : ws.length = ps.length := by rw [k2.length_eq, g1, List.length_map]
    have d : ws.length * 5 ≤ c * 5 := Nat.mul_le_mul_right _ (by omega)
    simp only [List.nil_append, J] at a; omega
  have hB : (runs ws.flatten).length ≤ K * (ls.length + 4 + c) :=
    Nat.le_trans (length_runs _ hVw) (Nat.mul_le_mul_left _ hlen)
  obtain ⟨cs, m1, m2, m3⟩ := exists_code (W := qs.flatten) (N := K * (ls.length + 4 + c)) (by rw [hW]; exact hB) hc
    fun p hpm => factor_of_mem (hp.mem_iff.2 hpm)
  simp only [codes, good, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨ws.flatten, ⟨ws.flatten.length, by omega, mem_words hVw, ?_⟩, cs, ?_, by rw [← hW, m3, e]⟩
  · exact @decide_eq_true _ (Classical.propDecidable _) ⟨hJw, s, by rw [← hW]; exact hs⟩
  · have : cs ∈ words (positions (K * (ls.length + 4 + c))) cs.length := ?_
    · rw [m1] at this; exact this
    refine mem_words fun x hx => ?_
    have := m2 x hx
    simp only [positions, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨x.1, by omega, x.2, by omega, rfl⟩

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := List.nodup_cons.1 hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2 fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    intro c
    obtain ⟨b, hb, e⟩ := List.mem_map.1 c
    exact h.1 (hf b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) e ▸ hb)

/-- If `c` pieces always suffice, there are few families: `K^M ≤ #codes` for `M = 3r`. -/
theorem few {K c r : Nat} (hK : 2 ≤ K) (all : ∀ w : List L, IsTangram w → CutsTo ShuffleSquare c w) :
    K ^ (3 * r) ≤ (good K (3 * r + 4 + c) (c * 5)).length *
      ((K * (3 * r + 4 + c) + 1) * (K * (3 * r + 4 + c) + 1)) ^ c := by
  let A := (List.range K).map fun i => i + 1
  have hA : A.Nodup := nodup_map_of_inj List.nodup_range fun a _ b _ e => by omega
  have memA : ∀ l ∈ A, 1 ≤ l ∧ l ≤ K := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have := List.mem_range.1 hi; omega
  have memw : ∀ n (ls : List Nat), ls ∈ words A n → ∀ l ∈ ls, l ∈ A := by
    intro n
    induction n with
    | zero => intro ls h; simp [words] at h; simp [h]
    | succ n ih =>
      intro ls h
      simp only [words, List.mem_flatMap, List.mem_map] at h
      obtain ⟨x, hx, v, hv, rfl⟩ := h
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hx
      · exact ih v hv l hl
  have hinj : ((words A (3 * r)).map tangramOf).Nodup := by
    refine nodup_map_of_inj (nodup_words hA _) fun a ha b hb e => ?_
    refine cyc_inj (3 * r) 0 a b (length_of_mem_words ha) (length_of_mem_words hb) ?_
      (fun l hl => (memA l (memw _ a ha l hl)).1) (fun l hl => (memA l (memw _ b hb l hl)).1)
      (0 :: fix (base a)) (0 :: fix (base b)) ?_
    · show (0 + 3 * r) % 3 = 0; omega
    · simpa [tangramOf, base] using e
  have := pigeonhole hinj (m := codes K (3 * r + 4 + c) (c * 5) c) (by
    intro t ht
    obtain ⟨ls, hls, rfl⟩ := List.mem_map.1 ht
    have hl := length_of_mem_words hls
    rw [← hl]
    exact mem_codes hK (fun l h => memA l (memw _ ls hls l h)) (all _ (tangram_fix _)))
  rw [List.length_map, length_words, length_codes] at this
  simpa [A] using this

theorem cast_pow (a : Nat) : ∀ n : Nat, ((a ^ n : Nat) : Rat) = (a : Rat) ^ n
  | 0 => by simp
  | n + 1 => by rw [Nat.pow_succ, Rat.pow_succ, ← cast_pow a n]; grind

/-- **Main theorem for three letters.** -/
theorem three_unbounded (c : Nat) : ∃ w : List (Fin 3), IsTangram w ∧ ¬ CutsTo ShuffleSquare c w := by
  apply Classical.byContradiction
  intro hno
  have all : ∀ w : List L, IsTangram w → CutsTo ShuffleSquare c w :=
    fun w hw => Classical.byContradiction fun h => hno ⟨w, hw, h⟩
  obtain ⟨t, ht⟩ : ∃ t : Nat, t = 1000 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  obtain ⟨K, hK⟩ : ∃ K : Nat, K = t ^ 17 := ⟨_, rfl⟩
  have hT : (1000 : Rat) ≤ (t : Rat) := by rw [ht]; exact Rat.le_refl
  have hne : (t : Rat) ≠ 0 := by grind
  have par : Par (t : Rat) ((2 * (t : Rat) ^ 27)⁻¹) ((t : Rat)⁻¹) K := by
    refine ⟨hT, by rw [hK, cast_pow], Rat.inv_mul_cancel _ ?_, Rat.inv_mul_cancel _ hne⟩
    have : 0 < (t : Rat) ^ 27 := Rat.pow_pos (by grind)
    grind
  have hK2 : 2 ≤ K := by
    rw [hK, Nat.pow_succ]
    have : 1 ≤ t ^ 16 := Nat.pow_pos ht1
    have := Nat.mul_le_mul this (show 2 ≤ t by omega); omega
  -- constants
  let D := 2 * c + 1
  let A := (20 * t ^ 29) ^ (c * 5) * t ^ 8 * K ^ (4 + c) * (2 * K) ^ D
  obtain ⟨r, hr⟩ := exists_large A (5 + c) D
  have h1 := few (r := r) hK2 all
  have h2 := length_good par rfl (3 * r + 4 + c) (c * 5)
  generalize hG : (good K (3 * r + 4 + c) (c * 5)).length = G at h1 h2
  generalize hz : ((t : Rat)⁻¹ ^ 29 * (1 / 20)) = z at h2
  have hzt : z * (20 * (t : Rat) ^ 29) = 1 := by
    rw [← hz]
    have : (t : Rat)⁻¹ ^ 29 * (t : Rat) ^ 29 = 1 := by rw [← rmul_pow, Rat.inv_mul_cancel _ hne]; grind
    grind
  have hKr : (1 : Rat) ≤ K := par.K1
  have hK0 := nat0 K
  -- an upper bound for G
  have h3 : (G : Rat) ≤ (20 * (t : Rat) ^ 29) ^ (c * 5) * (((3 * r + 4 + c + 1 : Nat) : Rat) * ((9 / 10 * (K : Rat)) ^ (3 * r + 4 + c) * (t : Rat) ^ 8)) := by
    have p : 0 ≤ (20 * (t : Rat) ^ 29) ^ (c * 5) := Rat.pow_nonneg (by have := par.pow1 29; grind)
    have a := mull h2 p
    have e : (20 * (t : Rat) ^ 29) ^ (c * 5) * ((G : Rat) * z ^ (c * 5)) = G * (z * (20 * (t : Rat) ^ 29)) ^ (c * 5) := by
      rw [rmul_pow z (20 * (t : Rat) ^ 29)]; grind
    have o : ∀ n : Nat, (1 : Rat) ^ n = 1 := by intro n; induction n with | zero => simp | succ n ih => rw [Rat.pow_succ, ih]; grind
    rw [e, hzt, o] at a; grind
  -- (9/10)^(3r) ≤ (4/5)^r
  have h4 : (9 / 10 * (K : Rat)) ^ (3 * r + 4 + c) ≤ (4 / 5 : Rat) ^ r * ((K : Rat) ^ (3 * r) * (K : Rat) ^ (4 + c)) := by
    rw [show 3 * r + 4 + c = 3 * r + (4 + c) by omega, rpow_add]
    have a : (9 / 10 * (K : Rat)) ^ (4 + c) ≤ (K : Rat) ^ (4 + c) := by
      rw [rmul_pow]
      have := mulr (pow_le_one (show (0 : Rat) ≤ 9 / 10 by grind) (by grind) (4 + c)) (Rat.pow_nonneg hK0 : 0 ≤ (K : Rat) ^ (4 + c))
      grind
    have b : (9 / 10 * (K : Rat)) ^ (3 * r) ≤ (4 / 5 : Rat) ^ r * (K : Rat) ^ (3 * r) := by
      rw [rmul_pow]
      refine mulr ?_ (Rat.pow_nonneg hK0)
      clear h1 h2 h3 hr hG
      induction r with
      | zero => simp
      | succ r ih =>
        have w0 : (4 / 5 : Rat) ^ (r + 1) = (4 / 5) ^ r * (4 / 5) := Rat.pow_succ ..
        rw [show 3 * (r + 1) = 3 * r + 3 by omega, rpow_add, w0]
        have w1 : (9 / 10 : Rat) ^ 3 ≤ 4 / 5 := by decide +kernel
        have w2 : (0 : Rat) ≤ (9 / 10 : Rat) ^ 3 := by decide +kernel
        exact mul2 ih w1 w2 (Rat.pow_nonneg (by decide +kernel))
    have := mul2 b a (Rat.pow_nonneg (by grind)) (mulnn (Rat.pow_nonneg (by grind)) (Rat.pow_nonneg hK0))
    grind
  -- the polynomial factor
  have h5 : (3 * r + 4 + c + 1) * ((K * (3 * r + 4 + c) + 1) * (K * (3 * r + 4 + c) + 1)) ^ c ≤
      (2 * K) ^ D * (2 * r + (5 + c)) ^ D := by
    have a1 : 3 * r + 4 + c + 1 ≤ 2 * K * (2 * r + (5 + c)) := by
      have := Nat.mul_le_mul_right (2 * r + (5 + c)) (show 2 ≤ 2 * K by omega); omega
    have a2 : K * (3 * r + 4 + c) + 1 ≤ 2 * K * (2 * r + (5 + c)) := by
      have b1 : K * (3 * r + 4 + c + 1) ≤ K * (2 * (2 * r + (5 + c))) := Nat.mul_le_mul_left _ (by omega)
      have b2 : K * (3 * r + 4 + c + 1) = K * (3 * r + 4 + c) + K := by rw [Nat.mul_succ]
      have b3 : K * (2 * (2 * r + (5 + c))) = 2 * K * (2 * r + (5 + c)) := by ac_rfl
      omega
    rw [← Nat.mul_pow]
    show _ ≤ _ ^ (2 * c + 1)
    rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul a2 a2) c) a1
  -- conclusion
  have h1' : (K : Rat) ^ (3 * r) ≤ (G : Rat) * ((((K * (3 * r + 4 + c) + 1) * (K * (3 * r + 4 + c) + 1)) ^ c : Nat) : Rat) := by
    rw [← cast_pow]
    have := Rat.natCast_le_natCast.2 h1
    rw [Rat.natCast_mul] at this; exact this
  have h5' : ((3 * r + 4 + c + 1 : Nat) : Rat) * ((((K * (3 * r + 4 + c) + 1) * (K * (3 * r + 4 + c) + 1)) ^ c : Nat) : Rat) ≤
      (((2 * K) ^ D * (2 * r + (5 + c)) ^ D : Nat) : Rat) := by
    rw [← Rat.natCast_mul]; exact Rat.natCast_le_natCast.2 h5
  generalize (((K * (3 * r + 4 + c) + 1) * (K * (3 * r + 4 + c) + 1)) ^ c : Nat) = P at h1' h5'
  have hN1 := nat0 (3 * r + 4 + c + 1)
  generalize ((3 * r + 4 + c + 1 : Nat) : Rat) = N1 at h3 h5' hN1
  have hr' : (4 : Rat) ^ r * (((20 * (t : Rat) ^ 29) ^ (c * 5) * (t : Rat) ^ 8 * (K : Rat) ^ (4 + c)) *
      (((2 * K) ^ D * (2 * r + (5 + c)) ^ D : Nat) : Rat)) < (5 : Rat) ^ r := by
    have := Rat.natCast_lt_natCast.2 hr
    simp only [A, Rat.natCast_mul, cast_pow] at this ⊢
    have e2 : ((20 : Nat) : Rat) = 20 := rfl
    have e4 : ((4 : Nat) : Rat) = 4 := rfl
    have e5 : ((5 : Nat) : Rat) = 5 := rfl
    rw [e2, e4, e5] at this
    grind
  generalize (((2 * K) ^ D * (2 * r + (5 + c)) ^ D : Nat) : Rat) = X at h5' hr'
  have q1 : 0 ≤ (20 * (t : Rat) ^ 29) ^ (c * 5) := Rat.pow_nonneg (by have := par.pow1 29; grind)
  have q2 : 0 ≤ (t : Rat) ^ 8 := by have := par.pow1 8; grind
  have q3 : 0 ≤ (K : Rat) ^ (4 + c) := Rat.pow_nonneg hK0
  have q4 : 0 < (K : Rat) ^ (3 * r) := Rat.pow_pos (by grind)
  have q5 : 0 ≤ (P : Rat) := nat0 P
  have q6 : 0 < (5 : Rat) ^ r := Rat.pow_pos (by decide)
  have q7 : 0 ≤ (4 / 5 : Rat) ^ r := Rat.pow_nonneg (by grind)
  have q8 : (4 / 5 : Rat) ^ r * 5 ^ r = 4 ^ r := by rw [← rmul_pow]; congr 1; grind
  generalize (20 * (t : Rat) ^ 29) ^ (c * 5) = Z at *
  generalize (t : Rat) ^ 8 = T8 at *
  generalize (K : Rat) ^ (4 + c) = Kc at *
  generalize (K : Rat) ^ (3 * r) = KM at *
  generalize (9 / 10 * (K : Rat)) ^ (3 * r + 4 + c) = La at *
  have s1 := mulr h3 q5
  have s2 := mull h4 (mulnn (mulnn q1 q2) (mulnn hN1 q5))
  have s3 := mull h5' (mulnn (mulnn q1 q2) (mulnn q7 (mulnn (Rat.le_of_lt q4) q3)))
  have s4 : KM ≤ (4 / 5 : Rat) ^ r * (KM * (Z * T8 * Kc * X)) := by grind
  have s5 := mulr s4 (Rat.le_of_lt q6)
  have s6 : (4 / 5 : Rat) ^ r * (KM * (Z * T8 * Kc * X)) * 5 ^ r = KM * (4 ^ r * (Z * T8 * Kc * X)) := by
    rw [← q8]; grind
  rw [s6] at s5
  have s7 := Rat.mul_lt_mul_of_pos_left hr' q4
  grind

/-! ## All alphabets with at least three letters -/

theorem Interleave.map {α β : Type} (f : α → β) {s t w : List α} (h : Interleave s t w) :
    Interleave (s.map f) (t.map f) (w.map f) := by
  induction h with
  | nil => exact .nil
  | left x _ ih => exact .left _ ih
  | right x _ ih => exact .right _ ih

/-- For every alphabet with at least three letters and every `c`, some tangram cannot be cut into at
most `c` factors that can be reordered into a shuffle square. -/
theorem shuffle_unbounded_three {k : Nat} (hk : 3 ≤ k) (c : Nat) :
    ∃ w : List (Fin k), IsTangram w ∧ ¬ CutsTo ShuffleSquare c w := by
  obtain ⟨w, hw, hn⟩ := three_unbounded c
  let f : Fin 3 → Fin k := fun x => ⟨x.1, by omega⟩
  let g : Fin k → Fin 3 := fun x => ⟨x.1 % 3, by omega⟩
  have gf : ∀ x, g (f x) = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  refine ⟨w.map f, ?_, ?_⟩
  · intro y
    by_cases h : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := h
      have : (w.map f).count (f x) = w.count x := by
        clear hw hn
        induction w with
        | nil => rfl
        | cons a w ih =>
          have e : (f a = f x) = (a = x) := propext ⟨fun h => by rw [← gf a, h, gf], fun h => by rw [h]⟩
          simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, e]
      rw [this]; exact hw x
    · rw [List.count_eq_zero_of_not_mem]
      intro hm
      obtain ⟨x, _, e⟩ := List.mem_map.1 hm
      exact h ⟨x, e⟩
  · rintro ⟨ps, qs, h1, h2, h3, s, h4⟩
    refine hn ⟨ps.map (List.map g), qs.map (List.map g), by simpa using h1, ?_, h3.map _, s.map g, ?_⟩
    · rw [← List.map_flatten, h2, List.map_map]
      have : g ∘ f = id := funext gf
      rw [this, List.map_id]
    · rw [← List.map_flatten]; exact h4.map g

/-- Conjecture 3 of Grytczuk–Pawlik–Pleszczyński (Symmetry 15 (2023), 1982) fails for all `k ≥ 3`. -/
theorem no_constant_three {k : Nat} (hk : 3 ≤ k) :
    ¬ ∃ c, ∀ w : List (Fin k), IsTangram w → CutsTo ShuffleSquare c w := fun ⟨c, h⟩ =>
  let ⟨w, hw, hn⟩ := shuffle_unbounded_three hk c
  hn (h w hw)

end Cutting
#print axioms Cutting.no_constant_three
