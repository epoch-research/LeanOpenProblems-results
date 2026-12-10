import Submission.Heavy.PHTerms

namespace PP.PH
open Finset Function
noncomputable section
open Classical

/-- A local atom already incorporates the lane identifications at a common root. -/
abbrev Atom (s : ℕ) := Option (Bool × Fin s)
def atom {s : ℕ} (i : Fin s) : Slot → Atom s
  | .main => some (false,i)
  | .via => some (true,i)
  | .leaf => none

def eval {s : ℕ} {V : Type} (f : Job → Atom s → V) (i : Fin s) (p : Node) :=
  f p.1 (atom i p.2)

def amap {s q : ℕ} (e : Fin s ↪ Fin q) : Atom s ↪ Atom q :=
  (Embedding.prodMap (Embedding.refl Bool) e).optionMap

@[simp] theorem amap_atom {s q : ℕ} (e : Fin s ↪ Fin q) (i : Fin s) (v : Slot) :
    amap e (atom i v) = atom (e i) v := by cases v <;> rfl

def parent : Job → Job
  | .seed => .seed
  | .star p .. | .fork p .. | .bud p _ => p

inductive Ordered : List Job → Prop
  | base : Ordered [.seed]
  | step {l j} : Ordered l → j.Valid → parent j ∈ l → j ∉ l → Ordered (j::l)

lemma Ordered.base_mem {l} (h : Ordered l) : Job.seed ∈ l := by induction h <;> simp_all

private theorem extendList {j : Job} {l l' : List Job} (h : Ordered l') (hj : j.Valid)
    (hp : parent j ∈ l') (hs : ∀ x ∈ l, x ∈ l') : ∃ l'', Ordered l'' ∧ j ∈ l'' ∧ ∀ x ∈ l, x ∈ l'' := by
  by_cases he : j ∈ l'
  · exact ⟨l',h,he,hs⟩
  · exact ⟨_,.step h hj hp he,List.mem_cons_self ..,fun x hx => List.mem_cons_of_mem _ (hs x hx)⟩

theorem scheduleOne {j : Job} (hj : j.Valid) {l} (hl : Ordered l) :
    ∃ l', Ordered l' ∧ j ∈ l' ∧ ∀ x ∈ l, x ∈ l' := by
  induction j generalizing l with
  | seed => exact ⟨l,hl,hl.base_mem,fun _ hx => hx⟩
  | star p m b r ih | fork p m r ih | bud p b ih =>
    obtain ⟨l',hl',hp,hs⟩ := ih hj.1 hl
    exact extendList hl' hj hp hs

theorem schedule (S : Finset Job) (h : ∀ j ∈ S, j.Valid) :
    ∃ l, Ordered l ∧ ∀ j ∈ S, j ∈ l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,.base,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨l,hl,hS⟩ := ih (fun x hx => h _ (mem_insert_of_mem hx))
    obtain ⟨l',hl',hj',hss⟩ := scheduleOne (h j (mem_insert_self ..)) hl
    exact ⟨_,hl',fun x hx => (mem_insert.mp hx).elim (fun he => he ▸ hj') (fun he => hss _ (hS _ he))⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} {r N : ℕ}

structure Placed (A : Arena G r N) (l : List Job) (s : ℕ) where
  f : Job → Atom s → V
  sep : ∀ {j}, j ∈ l → ∀ {k}, k ∈ l → ∀ {a b}, f j a = f k b → j = k ∧ a = b
  site : ∀ {j}, j ∈ l → ∀ i, (j.B → f j (atom i .main) ∈ A.W) ∧
    (¬ j.B → A.rich (f j (atom i .main)))
  adj : ∀ {j}, j ∈ l → ∀ e ∈ arcs j, e.1.1 ∈ l ∧ e.2.1 ∈ l ∧
    ∀ i, G.Adj (eval f i e.1) (eval f i e.2)

namespace Placed
variable {A : Arena G r N} {l : List Job} {s : ℕ}
def thin (P : Placed A l s) {q : ℕ} (e : Fin q ↪ Fin s) : Placed A l q where
  f j a := P.f j (amap e a)
  sep := by
    intro j hj k hk a b eq
    obtain ⟨h,h'⟩ := P.sep hj hk eq
    exact ⟨h,(amap e).injective h'⟩
  site hj i := P.site hj (e i)
  adj hj x hx := by
    obtain ⟨h,k,a⟩ := P.adj hj x hx
    exact ⟨h,k,fun i => by simpa [eval] using a (e i)⟩

def used (P : Placed A l s) : Finset V := l.toFinset.biUnion fun j => univ.image (P.f j)
lemma mem_used (P : Placed A l s) {j} (hj : j ∈ l) (a : Atom s) : P.f j a ∈ P.used :=
  mem_biUnion.mpr ⟨j,List.mem_toFinset.mpr hj,mem_image_of_mem _ (mem_univ a)⟩
lemma card_used (P : Placed A l s) : P.used.card ≤ l.length * (2*s+1) := by
  calc
    _ ≤ ∑ j ∈ l.toFinset, (univ.image (P.f j)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ l.toFinset, (2*s+1) := by
      gcongr with j
      simpa [Atom] using (card_image_le (s := univ) (f := P.f j))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*s+1) l.toFinset_card_le

/-- Glue a whole new block, including its dummy slots. -/
def add (P : Placed A l s) {j : Job} (hj : j ∉ l) (b : Atom s ↪ V)
    (fresh : ∀ a, b a ∉ P.used)
    (site : ∀ i, (j.B → b (atom i .main) ∈ A.W) ∧ (¬j.B → A.rich (b (atom i .main))))
    (adj : ∀ e ∈ arcs j, e.1.1 ∈ j::l ∧ e.2.1 ∈ j::l ∧
      ∀ i, G.Adj (eval (update P.f j b) i e.1) (eval (update P.f j b) i e.2)) :
    Placed A (j::l) s where
  f := update P.f j b
  sep := by
    intro k hk m hm a c he
    rcases List.mem_cons.mp hk with hkj|hk <;> rcases List.mem_cons.mp hm with hmj|hm
    · subst k; subst m; simpa using he
    · subst k
      have hm' : m ≠ j := fun h => hj (h ▸ hm)
      simp [hm'] at he
      exact (fresh a (he.symm ▸ P.mem_used hm c)).elim
    · subst m
      have hk' : k ≠ j := fun h => hj (h ▸ hk)
      simp [hk'] at he
      exact (fresh c (he ▸ P.mem_used hk a)).elim
    · have hk' : k ≠ j := fun h => hj (h ▸ hk)
      have hm' : m ≠ j := fun h => hj (h ▸ hm)
      exact P.sep hk hm (by simpa [hk',hm'] using he)
  site := by
    intro k hk i
    rcases List.mem_cons.mp hk with rfl|hk
    · simpa using site i
    · have hk' : k ≠ j := fun h => hj (h ▸ hk)
      simpa [hk'] using P.site hk i
  adj := by
    intro k hk x hx
    rcases List.mem_cons.mp hk with rfl|hk
    · exact adj x hx
    · obtain ⟨ha,hb,hc⟩ := P.adj hk x hx
      have a : x.1.1 ≠ j := fun h => hj (h ▸ ha)
      have b : x.2.1 ≠ j := fun h => hj (h ▸ hb)
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,fun i => by simpa [eval,a,b] using hc i⟩
end Placed

/-- Finite fresh distinct choices from lane-specific lists. -/
lemma select {X : Type} [Fintype X] {s : ℕ} (F : Finset X) (U : Fin s → Finset X)
    (h : ∀ i, F.card + s ≤ (U i).card) : ∃ f : Fin s ↪ X, ∀ i, f i ∈ U i ∧ f i ∉ F := by
  let Z := fun i => U i \ F
  obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective Z).mp (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    · calc S.card ≤ s := by simpa using S.card_le_univ
           _ ≤ (Z i).card := by have := card_le_card_sdiff_add_card (s := U i) (t := F); have := h i; dsimp [Z]; omega
           _ ≤ _ := card_le_card (subset_biUnion_of_mem Z hi))
  exact ⟨⟨f,hi⟩,fun i => mem_sdiff.mp (hf i)⟩

def block {s : ℕ} (v : V) (h m : Fin s ↪ V) (hv : ∀ i, h i ≠ v) (mv : ∀ i, m i ≠ v)
    (mh : ∀ i j, m i ≠ h j) : Atom s ↪ V where
  toFun
    | none => v
    | some (false,i) => h i
    | some (true,i) => m i
  inj' := by
    rintro (_|⟨_|_,i⟩) (_|⟨_|_,j⟩) he <;> dsimp at he <;>
      first | rfl | exact absurd he.symm (hv _) | exact absurd he (hv _)
            | exact absurd he.symm (mv _) | exact absurd he (mv _)
            | exact absurd he.symm (mh _ _) | exact absurd he (mh _ _)
            | congr 3; exact h.injective he | congr 3; exact m.injective he

/-- Having placed the root and lane heads, choose the lane vias and seal the block. -/
lemma finishBlock {s : ℕ} (F : Finset V) (v : V) (hv : v ∉ F) (h : Fin s ↪ V)
    (hh : ∀ i, h i ∉ F ∧ h i ≠ v) (M : Fin s → Finset V)
    (hm : ∀ i, F.card + 2*s+1 ≤ (M i).card) :
    ∃ b : Atom s ↪ V, (∀ a, b a ∉ F) ∧ b none = v ∧
      (∀ i, b (atom i .main) = h i) ∧ ∀ i, b (atom i .via) ∈ M i := by
  let Z := insert v (F ∪ univ.image h)
  have hz : Z.card ≤ F.card + s + 1 := by
    have := card_insert_le v (F ∪ univ.image h)
    have := card_union_le F (univ.image h)
    have : (univ.image h).card ≤ s := by simpa using (card_image_le (s := univ) (f := (h : _ → _)))
    dsimp [Z]; omega
  obtain ⟨m,hm'⟩ := select Z M (fun i => by specialize hm i; omega)
  have hno (i) : m i ≠ v ∧ m i ∉ F ∧ ∀ j, m i ≠ h j := by
    have := (hm' i).2; simpa [Z,eq_comm] using this
  refine ⟨block v h m (fun i => (hh i).2) (fun i => (hno i).1) (fun i => (hno i).2.2),?_,rfl,fun _ => rfl,fun i => (hm' i).1⟩
  rintro (_|⟨_|_,i⟩)
  · exact hv
  · exact (hh i).1
  · exact (hno i).2.1

end
end PP.PH
