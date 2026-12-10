import Submission.EG.Defs

/-! # Edge and end multisets for path partitions

Multiplicity is intentional: a singleton carries two ends and no edges. Such paths
will be discarded when passing to the final finset.
-/
namespace EG.PathPartition

abbrev Family := Multiset (List ℕ)

def links (l : List ℕ) : Multiset (Sym2 ℕ) :=
  ↑(List.zipWith (fun x y => s(x,y)) l l.tail)

def tips (l : List ℕ) : Multiset ℕ := ↑l.head?.toList + ↑l.getLast?.toList

abbrev used (P : Family) := P.bind links
abbrev ends (P : Family) := P.bind tips

def Valid (S : Finset ℕ) (l : List ℕ) : Prop := l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ S

def Sound (S : Finset ℕ) (P : Family) : Prop := ∀ l ∈ P, Valid S l

variable {S T : Finset ℕ} {P Q : Family} {a b x u : ℕ} {l : List ℕ}

@[simp] theorem sound_zero : Sound S 0 := by simp [Sound]
@[simp] theorem sound_cons : Sound S (l ::ₘ P) ↔ Valid S l ∧ Sound S P := by simp [Sound]
@[simp] theorem sound_add : Sound S (P + Q) ↔ Sound S P ∧ Sound S Q := by
  simp only [Sound, Multiset.mem_add]; grind

theorem Valid.mono (hl : Valid S l) (h : S ⊆ T) : Valid T l :=
  ⟨hl.1, hl.2.1, fun x hx => h (hl.2.2 x hx)⟩

theorem Sound.mono (hP : Sound S P) (h : S ⊆ T) : Sound T P := fun l hl => (hP l hl).mono h

@[simp] theorem links_nil : links [] = 0 := rfl
@[simp] theorem links_one (a : ℕ) : links [a] = 0 := rfl
@[simp] theorem links_cons (a b : ℕ) (l : List ℕ) :
    links (a :: b :: l) = s(a,b) ::ₘ links (b :: l) := rfl

@[simp] theorem links_finset (l : List ℕ) : (links l).toFinset = pathEdges l := rfl

@[simp] theorem tips_nil : tips [] = 0 := by simp [tips]
@[simp] theorem tips_one (a : ℕ) : tips [a] = {a} + {a} := by simp [tips]
@[simp] theorem tips_two (a b : ℕ) : tips [a,b] = {a} + {b} := by simp [tips]
@[simp] theorem mem_tips : x ∈ tips l ↔ l.head? = some x ∨ l.getLast? = some x := by simp [tips]

theorem mem_of_mem_tips (h : x ∈ tips l) : x ∈ l :=
  (mem_tips.mp h).elim List.mem_of_head? List.mem_of_getLast?

theorem links_glue (p q : List ℕ) (u : ℕ) :
    links (p ++ u :: q) = links (p ++ [u]) + links (u :: q) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p => simpa [Multiset.cons_add] using ih

theorem links_concat (l : List ℕ) (a b : ℕ) :
    links (l ++ [a,b]) = links (l ++ [a]) + {s(a,b)} := by
  simpa using links_glue l [b] a

@[simp] theorem links_reverse (l : List ℕ) : links l.reverse = links l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change links (l.reverse ++ [b,a]) = _
      rw [links_concat, ← List.reverse_cons, ih, Sym2.eq_swap (a := b) (b := a)]
      simp [add_comm]

@[simp] theorem tips_reverse (l : List ℕ) : tips l.reverse = tips l := by simp [tips, add_comm]

@[simp] theorem valid_reverse : Valid S l.reverse ↔ Valid S l := by simp [Valid, List.nodup_reverse]

/-- Attach a fresh vertex to a specified end (reversing the path if necessary). -/
theorem extend_path (hl : Valid S l) (hx : x ∈ tips l) (hu : u ∈ S) (huv : u ∉ l) :
    ∃ l', Valid S l' ∧ links l' = links l + {s(u,x)} ∧ tips l' + {x} = tips l + {u} := by
  have step (p : List ℕ) (hp : Valid S p) (hf : u ∉ p) (he : p.head? = some x) :
      ∃ q, Valid S q ∧ links q = links p + {s(u,x)} ∧ tips q + {x} = tips p + {u} := by
    obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp he
    refine ⟨u :: x :: r, ⟨by simp, hp.2.1.cons hf, ?_⟩, by simp [add_comm], ?_⟩
    · intro y hy; rcases List.mem_cons.mp hy with rfl | h
      · exact hu
      · exact hp.2.2 _ h
    · change ({u} + ↑(x :: r).getLast?.toList : Multiset ℕ) + {x} = ({x} + ↑(x :: r).getLast?.toList) + {u}
      ac_rfl
  rcases mem_tips.mp hx with h | h
  · exact step l hl huv h
  · simpa using step l.reverse (valid_reverse.mpr hl) (by simpa) (by simpa using h)

/-- Extend one path in a specified subfamily which avoids the new vertex. -/
theorem extend_family (hp : Sound S P) (hx : x ∈ ends P) (hu : u ∈ S)
    (hf : ∀ p ∈ P, u ∉ p) :
    ∃ Q, Sound S Q ∧ used Q = used P + {s(u,x)} ∧ ends Q + {x} = ends P + {u} := by
  obtain ⟨p, hP, hpx⟩ := Multiset.mem_bind.mp hx
  obtain ⟨q, hq, he, ht⟩ := extend_path (hp p hP) hpx hu (hf p hP)
  obtain ⟨L, rfl⟩ := Multiset.exists_cons_of_mem hP
  refine ⟨q ::ₘ L, sound_cons.mpr ⟨hq, (sound_cons.mp hp).2⟩, ?_, ?_⟩
  · simp only [used, Multiset.cons_bind, he]; ac_rfl
  · simp only [ends, Multiset.cons_bind]
    calc _ = (tips q + {x}) + L.bind tips := by ac_rfl
         _ = _ := by rw [ht]; ac_rfl

end EG.PathPartition
