import Submission.EG.LocalTrails

/-! # Circular travel and the four colors of a run -/
namespace EG184.Local
variable {U V : Type*}

def gap (p s t : ℕ) := (t+p-s)%p

theorem gap_eq {p s t : ℕ} (hs : s < p) (ht : t < p) :
    gap p s t = if s ≤ t then t-s else t+p-s := by
  unfold gap
  split_ifs with h
  · rw [show t+p-s = t-s+p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem gap_congr {p s t : ℕ} (hs : s < p) (ht : t < p) : s + gap p s t ≡ t [MOD p] := by
  rw [gap_eq hs ht]; split_ifs
  · rw [show s+(t-s) = t by omega]
  · rw [show s+(t+p-s) = t+p by omega]; exact Nat.modEq_iff_dvd.mpr (by simp)

theorem gap_add {p s t v : ℕ} (hs : s < p) (ht : t < p) (hv : v < p)
    (h : gap p s t + gap p t v < p) : gap p s v = gap p s t + gap p t v := by
  have he : s + (gap p s t + gap p t v) ≡ v [MOD p] := by
    rw [← Nat.add_assoc]; exact ((gap_congr hs ht).add_right _).trans (gap_congr ht hv)
  have h' : gap p s v ≡ gap p s t + gap p t v [MOD p] :=
    Nat.ModEq.add_left_cancel' s ((gap_congr hs hv).trans he.symm)
  unfold Nat.ModEq at h'
  simpa only [Nat.mod_eq_of_lt (show gap p s v < p from Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt h] using h'

theorem parent_cell (x : V → ℕ) (l : ℕ) (v : V) : cell x (l+1) v = cell x l v / 2 := by
  simp [cell, pow_succ, Nat.div_div_eq_div_mul]

theorem res_lt_iff (x : V → ℕ) (l : ℕ) {v w : V} (h : cell x l v = cell x l w) :
    x v % 2^l < x w % 2^l ↔ x v < x w := by
  have h1 := Nat.div_add_mod' (x v) (2^l)
  have h2 := Nat.div_add_mod' (x w) (2^l)
  change x v / 2^l = x w / 2^l at h
  rw [h] at h1; omega

private theorem shore_order {p : ℕ} (pos r : U → ℕ) (hp : ∀ b, pos b < p)
    (hr : ∀ b, r b < 2*p) (s : ℕ) (hs : s < p) (t : Track U)
    (hstart : 2*gap p s (pos t.src) ≤ r t.src)
    (hstep : ∀ e ∈ t.arcs, 0 < gap p (pos e.1) (pos e.2) ∧
      r e.1 + 2*gap p (pos e.1) (pos e.2) ≤ r e.2) :
    t.vs.Pairwise (fun b c => gap p s (pos b) < gap p s (pos c)) := by
  let lt' (b c : U) := gap p s (pos b) < gap p s (pos c)
  have : Trans lt' lt' lt' := ⟨lt_trans⟩
  apply List.IsChain.pairwise (R := lt')
  obtain ⟨b,T⟩ := t
  induction T generalizing b with
  | nil => exact .singleton _
  | cons c T ih =>
    obtain ⟨hg,hl⟩ := hstep (b,c) (List.mem_cons_self ..)
    change 2 * gap p s (pos b) ≤ r b at hstart
    change r b + 2*gap p (pos b) (pos c) ≤ r c at hl
    have hlt := hr c
    have he := gap_add hs (hp b) (hp c) (by omega)
    exact .cons_cons (by dsimp [lt']; rw [he]; exact Nat.lt_add_of_pos_right hg)
      (ih c (by change 2*gap p s (pos c) ≤ r c; omega) (fun e he => hstep _ (List.mem_cons_of_mem _ he)))

/-- Both shore traces advance strictly in the circle cut at their respective first vertices.
Color by shore and by which side of that first coordinate a vertex lies on. -/
theorem nice_expand (x : V → ℕ) (l a : ℕ) (R L : U → V)
    (hR : ∀ b, cell x l (R b) = 2*a+1) (hL : ∀ b, cell x l (L b) = 2*a)
    (r : U → ℕ) (hr : ∀ b, r b < 2*(2^l)) (t : Track U)
    (step : ∀ e ∈ t.arcs, 0 < circ x l (R e.1) (R e.2) ∧ 0 < circ x l (L e.1) (L e.2) ∧
      r e.1 + 2*(circ x l (R e.1) (R e.2) + circ x l (L e.1) (L e.2)) ≤ r e.2) :
    (expand R L t).Nice x := by
  classical
  let p := 2^l
  let pos (v : V) := x v % p
  have hb (v : V) : pos v < p := Nat.mod_lt _ (by dsimp [p]; positivity)
  let order (f : U → V) (b c : U) := gap p (pos (f t.src)) (pos (f b)) < gap p (pos (f t.src)) (pos (f c))
  have ord (f : U → V) (hf : f = R ∨ f = L) : t.vs.Pairwise (order f) := by
    apply shore_order (pos ∘ f) r (fun b => hb _) hr _ (hb _) t
    · simp [gap_eq (hb _) (hb _)]
    · intro e he
      obtain ⟨hg,hg',hle⟩ := step e he
      rcases hf with rfl | rfl
      · exact ⟨hg, by change r e.1 + 2*circ x l (f e.1) (f e.2) ≤ r e.2; omega⟩
      · exact ⟨hg', by change r e.1 + 2*circ x l (f e.1) (f e.2) ≤ r e.2; omega⟩
  let col (v : V) : Fin 4 := if cell x l v = 2*a then
    (if pos (L t.src) ≤ pos v then 0 else 1) else (if pos (R t.src) ≤ pos v then 2 else 3)
  have sep (b c : U) : col (L b) ≠ col (R c) := by
    simp only [col, hL, hR, Nat.add_one_ne_self, if_true, if_false]
    split <;> split <;> decide
  have same (f : U → V) (hf : f = R ∨ f = L) {b c : U} (hbc : order f b c) :
      f b ≠ f c ∧ (col (f b) = col (f c) → x (f b) < x (f c)) := by
    change gap p _ _ < gap p _ _ at hbc
    constructor
    · intro he; rw [he] at hbc; exact lt_irrefl _ hbc
    · intro he
      apply (res_lt_iff x l (v := f b) (w := f c) (by rcases hf with rfl | rfl <;> simp [hR,hL])).mp
      change pos (f b) < pos (f c)
      rw [gap_eq (hb _) (hb _), gap_eq (hb _) (hb _)] at hbc
      rcases hf with rfl | rfl <;>
        simp only [col, hR, hL, Nat.add_one_ne_self, if_true, if_false] at he <;>
        split_ifs at hbc he <;> omega
  let Q (v w : V) := v ≠ w ∧ (col v = col w → x v < x w)
  have cross {v w : V} (h : col v ≠ col w) : Q v w := ⟨fun e => h (congrArg col e),fun e => (h e).elim⟩
  have hQ : (expand R L t).vs.Pairwise Q := by
    rw [vs_expand, List.pairwise_flatMap]
    constructor
    · intro b _; simpa using cross (sep b b).symm
    · apply ((ord R (Or.inl rfl)).and (ord L (Or.inr rfl))).imp
      intro b c hc v hv w hw
      simp at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact same R (Or.inl rfl) hc.1
      · exact cross (sep c b).symm
      · exact cross (sep b c)
      · exact same L (Or.inr rfl) hc.2
  refine ⟨hQ.imp (fun h => h.1),col,fun i => ?_⟩
  rw [List.pairwise_map,List.pairwise_filter]
  exact hQ.imp fun h h1 h2 => h.2 ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm)

end EG184.Local
