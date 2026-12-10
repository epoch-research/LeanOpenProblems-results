import FormalConjecturesUtil

/-! # Decomposing a closed word into opposite walks -/

namespace Erdos571.Apex
open SimpleGraph Function Finset Fintype
open scoped Classical
universe u
variable {V : Type u}

/-- Walk of length `s`, represented by a vertex sequence with fixed ends. -/
abbrev Path (G : SimpleGraph V) (s : ℕ) (u v : V) :=
  {p : Fin (s+1) → V // p 0 = u ∧ p (Fin.last s) = v ∧ ∀ i : Fin s, G.Adj (p i.castSucc) (p i.succ)}

/-- A pair of walks from the same first to the same last vertex, both oriented forwards. -/
abbrev Cycles (G : SimpleGraph V) (s : ℕ) := (a : V × V) × Path G s a.1 a.2 × Path G s a.1 a.2

/-- A closed word is indexed without the repeated final vertex. -/
abbrev Word (G : SimpleGraph V) (n : ℕ) [NeZero n] := {f : Fin n → V // ∀ i, G.Adj (f i) (f (i+1))}

variable {G : SimpleGraph V} {s : ℕ}

/-- A pair of simple paths may meet only at their endpoints. -/
def Clean {u v : V} (p q : Path G s u v) : Prop :=
  Injective p.val ∧ Injective q.val ∧
    ∀ i j : Fin (s+1), 0 < i.val → i.val < s → p.val i ≠ q.val j

lemma clean_symm {u v : V} {p q : Path G s u v} (h : Clean p q) : Clean q p := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro i j hi his he
  by_cases h0 : j.val = 0
  · have hj : j = 0 := Fin.ext h0
    have hii := h.2.1 (he.trans ((congrArg _ hj).trans (p.prop.1.trans q.prop.1.symm)))
    have := congrArg Fin.val hii; omega
  by_cases hS : j.val = s
  · have hj : j = Fin.last s := Fin.ext hS
    have hii := h.2.1 (he.trans ((congrArg _ hj).trans (p.prop.2.1.trans q.prop.2.1.symm)))
    have h' := congrArg Fin.val hii; simp at h'; omega
  exact h.2.2 j i (by omega) (by have := j.isLt; omega) he.symm

/-- Index maps for the two paths in a closed word. -/
def firstIdx (hs : 0 < s) (i : Fin (s+1)) : Fin (2*s) := ⟨i.val, by have := i.isLt; omega⟩
def secondIdx (hs : 0 < s) (i : Fin (s+1)) : Fin (2*s) :=
  ⟨if i.val = 0 then 0 else 2*s - i.val, by have := i.isLt; split <;> omega⟩

private lemma val_one_aux (hs : 0 < s) [NeZero (2*s)] : (1 : Fin (2*s)).val = 1 := by
  change 1 % (2*s) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma first_step (hs : 0 < s) [NeZero (2*s)] (i : Fin s) :
    firstIdx hs i.castSucc + 1 = firstIdx hs i.succ := by
  apply Fin.ext; simp only [Fin.val_add_eq_ite, val_one_aux hs, firstIdx, Fin.val_castSucc, Fin.val_succ]
  have := i.isLt; split <;> omega

private lemma second_step (hs : 0 < s) [NeZero (2*s)] (i : Fin s) :
    secondIdx hs i.succ + 1 = secondIdx hs i.castSucc := by
  apply Fin.ext; simp only [Fin.val_add_eq_ite, val_one_aux hs, secondIdx, Fin.val_castSucc, Fin.val_succ]
  have := i.isLt; split_ifs <;> simp_all <;> omega

private lemma start_same (hs : 0 < s) : secondIdx hs 0 = firstIdx hs 0 := by
  apply Fin.ext; simp [secondIdx, firstIdx]
private lemma end_same (hs : 0 < s) : secondIdx hs (Fin.last s) = firstIdx hs (Fin.last s) := by
  apply Fin.ext; simp [secondIdx, firstIdx, hs.ne']; omega

/-- Read the two halves of a closed word starting from common endpoints. -/
def bisect (hs : 0 < s) [NeZero (2*s)] (w : Word G (2*s)) : Cycles G s :=
  ⟨(w.val (firstIdx hs 0), w.val (firstIdx hs (Fin.last s))),
    ⟨fun i => w.val (firstIdx hs i), rfl, rfl, fun i => by simpa [first_step] using w.prop (firstIdx hs i.castSucc)⟩,
    ⟨fun i => w.val (secondIdx hs i), congrArg _ (start_same hs), congrArg _ (end_same hs),
      fun i => by simpa [second_step] using (w.prop (secondIdx hs i.succ)).symm⟩⟩

/-- Vertex sequence obtained by concatenating the first path to the reversed second path. -/
def joinSeq (c : Cycles G s) (j : Fin (2*s)) : V :=
  if h : j.val ≤ s then c.2.1.val ⟨j.val, by omega⟩ else c.2.2.val ⟨2*s - j.val, by omega⟩

lemma joinSeq_first (hs : 0 < s) (c : Cycles G s) (i : Fin (s+1)) :
    joinSeq c (firstIdx hs i) = c.2.1.val i := by
  simp [joinSeq, firstIdx, (by have := i.isLt; omega : i.val ≤ s)]

lemma joinSeq_second (hs : 0 < s) (c : Cycles G s) (i : Fin (s+1)) :
    joinSeq c (secondIdx hs i) = c.2.2.val i := by
  by_cases hz : i.val = 0
  · have h : i = 0 := Fin.ext hz
    rw [h, start_same, joinSeq_first, c.2.1.prop.1, c.2.2.prop.1]
  by_cases ht : i.val = s
  · have h : i = Fin.last s := Fin.ext ht
    rw [h, end_same, joinSeq_first, c.2.1.prop.2.1, c.2.2.prop.2.1]
  have := i.isLt
  have hn : ¬ (2*s - i.val ≤ s) := by omega
  simp only [joinSeq, secondIdx, hz, ite_false, hn, dite_false]
  exact congrArg _ (Fin.ext (by dsimp <;> omega))

/-- Each directed step of a closed word comes from a step of one of its halves. -/
private lemma splitIdx (hs : 0 < s) (j : Fin (2*s)) :
    (∃ i : Fin s, j = firstIdx hs i.castSucc) ∨ (∃ i : Fin s, j = secondIdx hs i.succ) := by
  by_cases hj : j.val < s
  · exact Or.inl ⟨⟨j.val,hj⟩, Fin.ext rfl⟩
  · have := j.isLt
    refine Or.inr ⟨⟨2*s-j.val-1, by omega⟩, Fin.ext ?_⟩
    simp only [secondIdx, Fin.val_succ, Nat.add_one_ne_zero, if_false]; omega

/-- Glue a pair of walks back into one closed word. -/
def joinWord (hs : 0 < s) [NeZero (2*s)] (c : Cycles G s) : Word G (2*s) :=
  ⟨joinSeq c, fun j => by
    obtain ⟨i,rfl⟩ | ⟨i,rfl⟩ := splitIdx hs j
    · simpa [first_step, joinSeq_first] using c.2.1.prop.2.2 i
    · simpa [second_step, joinSeq_second] using (c.2.2.prop.2.2 i).symm⟩

private lemma cyc_ext {c d : Cycles G s} (ha : c.1 = d.1)
    (hp : ∀ i, c.2.1.val i = d.2.1.val i) (hq : ∀ i, c.2.2.val i = d.2.2.val i) : c = d := by
  rcases c with ⟨a,p,q⟩; rcases d with ⟨a',p',q'⟩; cases ha
  congr 2 <;> exact Subtype.ext (funext ‹_›)

/-- Cardinality-preserving change from a pair of half-walks to cyclic vertex words. -/
def cyclesWords (hs : 0 < s) [NeZero (2*s)] : Cycles G s ≃ Word G (2*s) where
  toFun := joinWord hs
  invFun := bisect hs
  left_inv := by
    intro c
    apply cyc_ext
    · exact Prod.ext ((joinSeq_first hs c 0).trans c.2.1.prop.1)
        ((joinSeq_first hs c (Fin.last s)).trans c.2.1.prop.2.1)
    · exact joinSeq_first hs c
    · exact joinSeq_second hs c
  right_inv := by
    intro w; apply Subtype.ext; funext j
    obtain ⟨i,rfl⟩ | ⟨i,rfl⟩ := splitIdx hs j
    · exact joinSeq_first ..
    · exact joinSeq_second ..

theorem clean_iff_injective (hs : 0 < s) [NeZero (2*s)] (c : Cycles G s) :
    Clean c.2.1 c.2.2 ↔ Injective ((cyclesWords hs c).val) := by
  change _ ↔ Injective (joinSeq c)
  constructor
  · intro hc i j hij
    obtain ⟨a,rfl⟩ | ⟨a,rfl⟩ := splitIdx hs i <;> obtain ⟨b,rfl⟩ | ⟨b,rfl⟩ := splitIdx hs j
    all_goals simp only [joinSeq_first, joinSeq_second] at hij
    · exact congrArg _ (hc.1 hij)
    · by_cases ha : a.val = 0
      · have ha0 : a.castSucc = 0 := Fin.ext ha
        rw [ha0] at hij ⊢
        have he : b.succ = 0 := hc.2.1 (hij.symm.trans (c.2.1.prop.1.trans c.2.2.prop.1.symm))
        rw [he, start_same]
      · exact (hc.2.2 a.castSucc b.succ (Nat.pos_of_ne_zero ha) a.isLt hij).elim
    · by_cases hb : b.val = 0
      · have hb0 : b.castSucc = 0 := Fin.ext hb
        rw [hb0] at hij ⊢
        have he : a.succ = 0 := hc.2.1 (hij.trans (c.2.1.prop.1.trans c.2.2.prop.1.symm))
        rw [he, start_same]
      · exact (hc.2.2 b.castSucc a.succ (Nat.pos_of_ne_zero hb) b.isLt hij.symm).elim
    · exact congrArg _ (hc.2.1 hij)
  · intro hc
    refine ⟨?_,?_,?_⟩
    · intro i j h
      have hh := hc (((joinSeq_first hs c i).trans h).trans (joinSeq_first hs c j).symm)
      exact Fin.ext (congrArg (fun z : Fin (2*s) => z.val) hh)
    · intro i j h
      have hh := congrArg Fin.val (hc (((joinSeq_second hs c i).trans h).trans (joinSeq_second hs c j).symm))
      simp only [secondIdx] at hh; apply Fin.ext
      have := i.isLt; have := j.isLt; split_ifs at hh <;> omega
    · intro i j hi his h
      have hh := congrArg Fin.val (hc (((joinSeq_first hs c i).trans h).trans (joinSeq_second hs c j).symm))
      simp only [firstIdx, secondIdx] at hh; have := j.isLt; split_ifs at hh <;> omega

/-- Rotation of cyclic words by one step. -/
def rotate (n : ℕ) [NeZero n] : Word G n ≃ Word G n where
  toFun w := ⟨fun i => w.val (i+1), fun i => w.prop (i+1)⟩
  invFun w := ⟨fun i => w.val (i-1), fun i => by simpa using w.prop (i-1)⟩
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp

end Erdos571.Apex
