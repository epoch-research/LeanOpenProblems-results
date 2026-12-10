import Submission.Proof.FiberSweepSample

/-! One word per slice. Concatenation across strands is allowed: bins need
not be cells. Names are the preceding sampled label, or `none` at the start.
A seam move permutes entire oriented subwords; its cost is per joint, not
per label of the fragments. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
variable {G : Type*}

abbrev Visits (G : Type*) := Finset (Option G × G)

def lastKey (s : Bits G) : Option G → List G → Option G
  | k, [] => k
  | k, a::l => lastKey s (if s a then some a else k) l

def draw (s : Bits G) : Option G → List G → Visits G
  | _, [] => ∅
  | k, a::l => if s a then draw s (some a) l else insert (k,a) (draw s k l)

theorem draw_length (s : Bits G) (k : Option G) (l : List G) : (draw s k l).card ≤ l.length := by
  induction l generalizing k with
  | nil => simp [draw]
  | cons a l ih => cases e : s a <;> simp [draw,e] <;> grind [card_insert_le]

theorem draw_append (s : Bits G) (k : Option G) (l m : List G) :
    draw s k (l++m) = draw s k l ∪ draw s (lastKey s k l) m := by
  induction l generalizing k with
  | nil => simp [draw,lastKey]
  | cons a l ih => cases e : s a <;> simp [draw,lastKey,e,ih]

private theorem strip {α : Type*} [DecidableEq α] {A B C : Finset α} :
    ((C ∪ A) \ (C ∪ B)).card ≤ (A \ B).card := by
  apply card_le_card; intro x; simp; tauto

private theorem insert_both {α : Type*} [DecidableEq α] {A B : Finset α} {a b : α} :
    ((insert a A) \ (insert b B)).card ≤ 1+(A\B).card := by
  refine (card_le_card (t := insert a (A\B)) ?_).trans ?_
  · intro x; simp; tauto
  · grind [card_insert_le]

private theorem insert_new {α : Type*} [DecidableEq α] {A B : Finset α} {a : α} :
    ((insert a A) \ B).card ≤ 1+(A\B).card := by
  refine (card_le_card (t := insert a (A\B)) ?_).trans ?_
  · intro x; simp; tauto
  · grind [card_insert_le]

/-- Only the initial run sees a change of the incoming name. -/
theorem rekey (s : Bits G) (l : List G) (a b : Option G) :
    (draw s a l \ draw s b l).card ≤ run s l := by
  induction l with
  | nil => simp [draw,run]
  | cons x l ih => cases e : s x <;> simp [draw,run,e]; exact insert_both.trans (Nat.add_le_add_left ih 1)

theorem endpoint_patch (s : Bits G) (k : Option G) (a : G) (l : List G) :
    (draw s k (a::l) \ draw s k l).card ≤ 1+(if s a then run s l else 0) ∧
    (draw s k l \ draw s k (a::l)).card ≤ 1+(if s a then run s l else 0) := by
  cases e : s a
  · simp only [draw,e,Bool.false_eq_true,if_false,add_zero]; constructor
    · simpa using (insert_new (A := draw s k l) (B := draw s k l) (a := (k,a)))
    · simp [sdiff_eq_empty_iff_subset.mpr (subset_insert ..)]
  · simp only [draw,e,if_true]; constructor <;> exact (rekey ..).trans (by omega)

theorem swap_patch (s : Bits G) (k : Option G) (a b : G) (l : List G) :
    (draw s k (b::a::l) \ draw s k (a::b::l)).card ≤
      (if s a then 1 else 0)+(if s b then 1 else 0)+
      (if s a = true ∧ s b = true then run s l else 0) := by
  cases i : s a <;> cases j : s b <;> simp [draw,i,j,Finset.insert_comm]
  · simpa using (insert_both (A := draw s (some b) l) (B := draw s (some b) l) (a := (some b,a)) (b := (k,a)))
  · simpa using (insert_both (A := draw s (some a) l) (B := draw s (some a) l) (a := (k,b)) (b := (some a,b)))
  · exact (rekey ..).trans (by omega)

/-- If the old word contains a fragment intact, restarting that fragment with
a different predecessor costs just its outgoing prefix. -/
theorem fragment (s : Bits G) (k : Option G) (w l : List G) (h : ∃ x y, w=x++l++y) :
    (draw s k l \ draw s none w).card ≤ run s l := by
  obtain ⟨x,y,rfl⟩ := h
  have sub : draw s (lastKey s none x) l ⊆ draw s none (x++l++y) := by
    rw [List.append_assoc,draw_append,draw_append]; exact (subset_union_left ..).trans (subset_union_right ..)
  exact (card_le_card (sdiff_subset_sdiff_right _ sub)).trans (rekey ..)

theorem reassemble (s : Bits G) (k : Option G) (w : List G) (chunks : List (List G))
    (h : ∀ l ∈ chunks, ∃ x y, w=x++l++y) :
    (draw s k chunks.flatten \ draw s none w).card ≤ (chunks.map (run s)).sum := by
  induction chunks generalizing k with
  | nil => simp [draw]
  | cons l ls ih =>
    simp only [List.flatten_cons,draw_append,union_sdiff_distrib,List.map_cons,List.sum_cons]
    exact (card_union_le ..).trans (Nat.add_le_add (fragment _ _ _ _ (h _ (by simp)))
      (ih _ fun m hm => h _ (by simp [hm])))

/-- A sample-independent edit script. `seam` can forget fragments too;
repeating a graph is prohibited in all incoming marked words. -/
inductive Edit (G : Type*) : List G → List G → Type _ where
  | push (x : List G) (a : G) (l : List G) (nd : (a::l).Nodup) : Edit G (x++l) (x++a::l)
  | pop (x : List G) (a : G) (l : List G) (nd : (a::l).Nodup) : Edit G (x++a::l) (x++l)
  | swap (x : List G) (a b : G) (l : List G) (nd : (a::b::l).Nodup) :
      Edit G (x++a::b::l) (x++b::a::l)
  | seam (w : List G) (chunks : List (List G)) (nd : ∀ l ∈ chunks, l.Nodup)
      (sub : ∀ l ∈ chunks, ∃ x y, w=x++l++y) : Edit G w chunks.flatten

variable [Fintype G]

/-- The cost is **one per endpoint**, `3p` per true adjacent exchange, and
`1/p` per outgoing seam fragment, irrespective of the lengths of the strands. -/
def Edit.cost {u v : List G} : Edit G u v → ℝ → ℝ
  | .push .., _ => 2
  | .pop .., _ => 2
  | .swap .., p => 3*p
  | .seam _ c .., p => c.length / p

private theorem mean_endpoint {p : ℝ} (hp : 0<p) (h1 : p≤1) (a : G) (l : List G) (nd : (a::l).Nodup) :
    mean p (fun s => (1 + (if s a then run s l else 0) : ℕ)) ≤ 2 := by
  have h := run_bill hp h1 {a} l nd.of_cons (by simp; exact fun i hi e => (List.nodup_cons.mp nd).1 (e ▸ hi))
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ite,Nat.cast_zero,mean_add,mean_const];
  simp [hp.ne'] at h; linarith

private theorem mean_swap {p : ℝ} (hp : 0<p) (h1 : p≤1) (a b : G) (l : List G) (nd : (a::b::l).Nodup) :
    mean p (fun s => ((if s a then 1 else 0)+(if s b then 1 else 0)+
      (if s a = true ∧ s b = true then run s l else 0) : ℕ)) ≤ 3*p := by
  have ne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have r := run_bill hp h1 {a,b} l nd.of_cons.of_cons (by
    intro i hi; simp only [mem_insert,mem_singleton,not_or]; constructor
    · rintro rfl; exact (List.nodup_cons.mp nd).1 (by simp [hi])
    · rintro rfl; exact (List.nodup_cons.mp nd.of_cons).1 hi)
  have single (i : G) := cylinder p {i} ∅ (by simp)
  simp [Fits] at single
  simp [ne,pow_two,hp.ne'] at r
  push_cast; rw [mean_add,mean_add,single,single]; linarith

private theorem mean_runs {p : ℝ} (hp : 0<p) (h1 : p≤1) (c : List (List G)) (nd : ∀ l ∈ c, l.Nodup) :
    mean p (fun s => ((c.map (run s)).sum : ℝ)) ≤ c.length/p := by
  induction c with
  | nil => simp [mean_const]
  | cons l ls ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mean_add,List.length_cons,Nat.cast_succ,add_div]
    have h := run_bill hp h1 ∅ l (nd _ (by simp)) (by simp)
    simp at h; rw [one_div]; linarith [ih fun m hm => nd m (by simp [hm])]

theorem Edit.new_visits {u v : List G} (e : Edit G u v) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => ((draw s none v \ draw s none u).card : ℝ)) ≤ e.cost p := by
  cases e with
  | push x a l nd =>
    have h (s : Bits G) := strip (C := draw s none x) (A := draw s (lastKey s none x) (a::l)) (B := draw s (lastKey s none x) l)
    refine (mean_le hp.le h1 fun s => ?_).trans (mean_endpoint hp h1 a l nd)
    exact_mod_cast (by rw [draw_append,draw_append]; exact (h s).trans (endpoint_patch s (lastKey s none x) a l).1 :
      (draw s none (x++a::l) \ draw s none (x++l)).card ≤ 1+(if s a then run s l else 0))
  | pop x a l nd =>
    refine (mean_le hp.le h1 fun s => ?_).trans (mean_endpoint hp h1 a l nd)
    exact_mod_cast (by rw [draw_append,draw_append]; exact strip.trans (endpoint_patch s (lastKey s none x) a l).2 :
      (draw s none (x++l) \ draw s none (x++a::l)).card ≤ 1+(if s a then run s l else 0))
  | swap x a b l nd =>
    refine (mean_le hp.le h1 fun s => ?_).trans (mean_swap hp h1 a b l nd)
    exact_mod_cast (by rw [draw_append,draw_append]; exact strip.trans (swap_patch s (lastKey s none x) a b l) :
      (draw s none (x++b::a::l) \ draw s none (x++a::b::l)).card ≤
        (if s a then 1 else 0)+(if s b then 1 else 0)+(if s a = true ∧ s b = true then run s l else 0))
  | seam w c nd sub =>
    refine (mean_le hp.le h1 fun s => ?_).trans (mean_runs hp h1 c nd)
    exact_mod_cast reassemble s none _ c sub

end
end Research104.FiberSweep
