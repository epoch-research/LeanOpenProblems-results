import Submission.Proof.FiberSweepWord

/-! Incoming marks, actual visits, and deterministic per-window capacity.
We keep only the *first* H possible first witnesses following a separator;
we do not truncate the gap when billing visits. Thus one empty-run tail,
not a conditional independence assertion at a multiple tie, suffices. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSimpArgs false
variable {G : Type*}

inductive Movie (G : Type*) : List G → Type _ where
  | start (w : List G) : Movie G w
  | step {u v} : Movie G u → Edit G u v → Movie G v

def Movie.states {v : List G} : Movie G v → Finset (List G)
  | .start w => {w}
  | .step (v := v) m _ => insert v m.states

theorem Movie.current {v : List G} (m : Movie G v) : v ∈ m.states := by cases m <;> simp [Movie.states]

def Movie.used {v : List G} (m : Movie G v) (s : Bits G) : Visits G := m.states.biUnion (draw s none)

def Movie.budget [Fintype G] {v : List G} : Movie G v → ℝ → ℝ
  | .start w, _ => w.length
  | .step m e, p => m.budget p + e.cost p

theorem Movie.mean_used [Fintype G] {v : List G} (m : Movie G v) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => ((m.used s).card : ℝ)) ≤ m.budget p := by
  induction m with
  | start w =>
    simp only [Movie.used,Movie.states,singleton_biUnion, Movie.budget]; rw [←mean_const (G := G) p (w.length : ℝ)]
    exact mean_le hp.le h1 (fun s => by exact_mod_cast draw_length s none w)
  | @step u v m e ih =>
    have extra (s : Bits G) : (((m.step e).used s).card : ℝ) ≤
        ((m.used s).card : ℝ) + ((draw s none v \ draw s none u).card : ℝ) := by
      have sub : (m.step e).used s ⊆ m.used s ∪ (draw s none v \ draw s none u) := by
        intro i hi; obtain ⟨w,hw,hit⟩ := mem_biUnion.mp hi
        rcases mem_insert.mp hw with eq|hw
        · by_cases hz : i ∈ draw s none u
          · exact mem_union_left _ (mem_biUnion.mpr ⟨u,m.current,hz⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨eq ▸ hit,hz⟩)
        · exact mem_union_left _ (mem_biUnion.mpr ⟨w,hw,hit⟩)
      exact_mod_cast (card_le_card sub).trans (card_union_le ..)
    apply (mean_le hp.le h1 extra).trans; rw [mean_add]; exact add_le_add ih (e.new_visits hp h1)

structure Mark (G : Type*) where
  pre : List G
  a : G
  tail : List G
  post : List G
  b : G
  witness : b ∈ a::tail

def Mark.block (m : Mark G) := m.a::m.tail
def Mark.word (m : Mark G) := m.pre ++ (m.block ++ m.post)
def Mark.key (m : Mark G) (s : Bits G) := lastKey s none m.pre
def Mark.slot (m : Mark G) (s : Bits G) := run s m.pre.reverse

def Mark.Keep (m : Mark G) (s : Bits G) (H : ℕ) : Prop :=
  (∀ g ∈ m.block, s g = false) ∧ m.slot s < H

private theorem block_seen (s : Bits G) (k : Option G) (l : List G) (no : ∀ g ∈ l, s g = false)
    (g : G) (hg : g ∈ l) : (k,g) ∈ draw s k l := by
  induction l with
  | nil => simp at hg
  | cons a l ih => rw [draw,no _ (by simp)]; simp only [Bool.false_eq_true,if_false,mem_insert,Prod.mk.injEq,true_and]
                   rcases List.mem_cons.mp hg with rfl|hg
                   · exact Or.inl rfl
                   · exact Or.inr (ih (fun i hi => no _ (by simp [hi])) hg)

theorem Mark.visitors (m : Mark G) {s : Bits G} {H : ℕ} (hk : m.Keep s H) :
    (m.key s,m.a) ∈ draw s none m.word ∧ (m.key s,m.b) ∈ draw s none m.word := by
  have forAll (g : G) (h : g ∈ m.block) := block_seen s (m.key s) m.block hk.1 g h
  rw [Mark.word,draw_append,draw_append]; constructor <;> apply mem_union_right <;> apply mem_union_left
  · exact forAll _ (List.mem_cons_self ..)
  · exact forAll _ m.witness

private theorem last_append (s : Bits G) (k : Option G) (l w : List G) :
    lastKey s k (l++w)=lastKey s (lastKey s k l) w := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp [lastKey,ih]

private def origin (w : List G) (k : Option G) := k.elim 0 (fun a => w.idxOf a+1)

private theorem address (s : Bits G) (l r : List G) (nd : (l++r).Nodup) :
    origin (l++r) (lastKey s none l)+run s l.reverse=l.length := by
  induction l using List.reverseRecOn generalizing r with
  | nil => simp [lastKey,origin,run]
  | append_singleton l a ih =>
    simp only [List.append_assoc,List.singleton_append] at nd ⊢
    obtain ⟨_,_,sep⟩ := List.nodup_append.mp nd
    have na : a ∉ l := fun ha => sep _ ha _ (by simp) rfl
    cases e : s a <;> simp [last_append,lastKey,e,run,origin,List.idxOf_append_of_notMem na]
    have h := ih (a::r) nd; unfold origin at h; omega

/-- A first witness is determined in the incoming word by separator and slot.
This includes the unsampled initial gap. -/
theorem Mark.same_left (m n : Mark G) (s : Bits G) (w : m.word=n.word) (nd : m.word.Nodup)
    (hk : m.key s=n.key s) (hs : m.slot s=n.slot s) : m.a=n.a := by
  have h := address s m.pre (m.block++m.post) nd
  have e := address s n.pre (n.block++n.post) (show n.word.Nodup from w ▸ nd)
  change origin m.word (m.key s)+m.slot s=_ at h
  change origin n.word (n.key s)+n.slot s=_ at e
  rw [w,hk,hs] at h
  have len : m.pre.length=n.pre.length := h.symm.trans e
  have drop := congrArg (List.drop m.pre.length) w
  rw [Mark.word,List.drop_left,len,Mark.word,List.drop_left] at drop
  simpa [Mark.block] using congrArg List.head? drop

private theorem run_le_length (s : Bits G) (l : List G) : run s l ≤ l.length := by
  induction l with | nil => rfl | cons a l ih => cases e : s a <;> simp [run,e]; omega

private theorem misses_take (s : Bits G) (H : ℕ) (l : List G) (h : H ≤ run s l) :
    ∀ a ∈ l.take H, s a=false := by
  induction H generalizing l with
  | zero => simp
  | succ H ih =>
    cases l with
    | nil => simp [run] at h
    | cons a l =>
      cases e : s a <;> simp [run,e] at h
      simp only [List.take_succ_cons,List.forall_mem_cons]; exact ⟨e,ih _ (by omega)⟩

private theorem tail_bound [Fintype G] (l : List G) (nd : l.Nodup) (H : ℕ) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => if H ≤ run s l then 1 else 0) ≤ (1-p)^H := by
  by_cases n : H ≤ l.length
  · let S := (l.take H).toFinset
    have sz : S.card=H := by
      rw [List.toFinset_card_of_nodup (nd.sublist (List.take_sublist ..)),List.length_take,min_eq_left n]
    calc
      _ ≤ mean p (fun s => if Fits ∅ S s then 1 else 0) := by
        apply mean_le hp.le h1; intro s; split_ifs with h e e <;> try norm_num
        exact (e (by simpa [Fits,S] using misses_take s H l h)).elim
      _ = _ := by rw [cylinder _ _ _ (by simp),sz]; simp
  · have h (s : Bits G) : ¬ H ≤ run s l := fun e => n (e.trans (run_le_length ..))
    simp [h,mean_const,pow_nonneg (sub_nonneg.mpr h1)]

theorem Mark.mean_loss [Fintype G] (m : Mark G) (nd : m.word.Nodup) (H : ℕ) {p : ℝ} (hp : 0<p) (h1 : p≤1) :
    mean p (fun s => if m.Keep s H then 0 else 1) ≤ m.block.length*p+(1-p)^H := by
  let B := m.block.toFinset
  have hB : B.card=m.block.length := List.toFinset_card_of_nodup (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have bound (s : Bits G) : (if m.Keep s H then (0:ℝ) else 1) ≤
      (∑ g ∈ B, if s g then (1:ℝ) else 0)+(if H ≤ run s m.pre.reverse then 1 else 0) := by
    have nn : 0 ≤ ∑ g ∈ B, if s g then (1:ℝ) else 0 := sum_nonneg fun _ _ => by split <;> norm_num
    by_cases hk : m.Keep s H
    · simp only [hk,if_true]; split <;> linarith
    · rw [if_neg hk]; by_cases hl : H ≤ run s m.pre.reverse
      · simp [hl,nn]
      · obtain ⟨g,hg,eg⟩ : ∃ g ∈ B, s g=true := by simpa [Mark.Keep,Mark.slot,B,hl] using hk
        have hle := single_le_sum (f := fun g => if s g then (1:ℝ) else 0) (fun _ _ => by split <;> norm_num) hg
        simpa [eg,hl] using hle
  apply (mean_le hp.le h1 bound).trans; rw [mean_add,mean_sum]
  have single (g : G) : mean p (fun s : Bits G => if s g then 1 else 0)=p := by simpa [Fits] using cylinder p {g} ∅ (by simp)
  simp_rw [single,sum_const,nsmul_eq_mul,hB]; apply add_le_add_right
  exact tail_bound _ (by simpa using (List.nodup_append.mp nd).1) _ hp h1

end
end Research104.FiberSweep
