import Submission.EG.Basic

/-! # Bookkeeping for path insertion

We count edges with multiplicity, so an equality to the underlying multiset of
an `Edges` certifies both coverage and disjointness. A singleton vertex word has
two endpoint occurrences and no edges. -/

namespace EG.PathPrep

/-- The multiset of consecutive, unordered edges of a vertex word. -/
def links : List ℕ → Multiset Edge
  | a :: b :: l => {edge a b} + links (b :: l)
  | _ => 0

/-- The first vertex, or no vertex if the word is empty. -/
def front : List ℕ → Multiset ℕ
  | [] => 0
  | a :: _ => {a}

/-- Endpoint occurrences; this counts a singleton word twice. -/
def ends (l : List ℕ) : Multiset ℕ := front l + front l.reverse

/-- Aggregate a multiset statistic over a family of words (or arms). -/
def bag {α β : Type*} (f : α → Multiset β) (L : List α) : Multiset β := (L.map f).sum

abbrev load (P : List (List ℕ)) (v : ℕ) := (bag ends P).count v

private theorem front_ne_nil {l : List ℕ} (hn : l ≠ []) : front l = {l.head hn} := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil hn; rfl

theorem ends_ne_nil {l : List ℕ} (hn : l ≠ []) : ends l = {l.head hn} + {l.getLast hn} := by
  rw [ends, front_ne_nil hn, front_ne_nil (show l.reverse ≠ [] by simpa), List.head_reverse]

@[simp] theorem bag_nil {α β : Type*} (f : α → Multiset β) : bag f [] = 0 := rfl
@[simp] theorem bag_cons {α β : Type*} (f : α → Multiset β) (a : α) (L : List α) :
    bag f (a :: L) = f a + bag f L := rfl
@[simp] theorem bag_append {α β : Type*} (f : α → Multiset β) (L M : List α) :
    bag f (L ++ M) = bag f L + bag f M := by simp [bag]

theorem bag_perm {α β : Type*} (f : α → Multiset β) {L M : List α} (h : L.Perm M) :
    bag f L = bag f M := (h.map f).sum_eq

theorem mem_bag {α β : Type*} {x : β} {f : α → Multiset β} {L : List α} :
    x ∈ bag f L ↔ ∃ a ∈ L, x ∈ f a := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- A word through `u`, with both arms listed from the centre out. -/
def joinAt (u : ℕ) (a b : List ℕ) : List ℕ := a.reverse ++ (u :: b)

@[simp] theorem reverse_joinAt (u : ℕ) (a b : List ℕ) :
    (joinAt u a b).reverse = joinAt u b a := by simp [joinAt, List.append_assoc]

theorem links_joinAt (u : ℕ) (a b : List ℕ) :
    links (joinAt u a b) = links (u :: a) + links (u :: b) := by
  induction a generalizing u b with
  | nil => simp [joinAt, links]
  | cons v a ih =>
    have he : joinAt u (v :: a) b = joinAt v a (u :: b) := by simp [joinAt, List.append_assoc]
    rw [he, ih]
    change links (v :: a) + ({edge v u} + links (u :: b)) =
      ({edge u v} + links (v :: a)) + links (u :: b)
    rw [edge_comm v u]; ac_rfl

@[simp] theorem links_reverse (l : List ℕ) : links l.reverse = links l := by
  cases l with
  | nil => rfl
  | cons a l => simpa [joinAt, links] using links_joinAt a l []

@[simp] theorem ends_reverse (l : List ℕ) : ends l.reverse = ends l := by
  simp [ends, add_comm]

/-- Valid words in the intermediate decomposition may have just one vertex. -/
def Valid (W : Finset ℕ) (l : List ℕ) : Prop := l.Nodup ∧ l ≠ [] ∧ l.toFinset ⊆ W

theorem valid_perm {W : Finset ℕ} {l r : List ℕ} (h : l.Perm r) (hl : Valid W l) :
    Valid W r := by
  refine ⟨h.nodup_iff.mp hl.1, ?_, ?_⟩
  · intro hr; subst r; exact hl.2.1 (List.perm_nil.mp h)
  · intro x hx; exact hl.2.2 (List.mem_toFinset.mpr (h.mem_iff.mpr (List.mem_toFinset.mp hx)))

/-- For a nonempty arm, keep its near and far vertices as one ordered port. -/
def port (a : List ℕ) : Multiset (ℕ × ℕ) :=
  if h : a = [] then 0 else {(a.head h, a.getLast h)}

abbrev near (A : Multiset (ℕ × ℕ)) := A.map Prod.fst
abbrev far (A : Multiset (ℕ × ℕ)) := A.map Prod.snd

/-- An empty arm has its endpoint at the centre. -/
def stub (u : ℕ) (a : List ℕ) : Multiset ℕ := if a = [] then {u} else 0

theorem links_arm (u : ℕ) (a : List ℕ) :
    links (u :: a) = links a + (near (port a)).map (edge u) := by
  cases a with
  | nil => simp [links, port]
  | cons v a => simp [links, port, add_comm]

private theorem front_joinAt (u : ℕ) (a b : List ℕ) :
    front (joinAt u a b) = stub u a + far (port a) := by
  by_cases h : a = []
  · simp [h, joinAt, front, port, stub]
  · have hn : a.reverse ≠ [] := by simpa
    obtain ⟨v,t,he⟩ := List.exists_cons_of_ne_nil hn
    have hv : v = a.getLast h := by
      rw [← List.head_reverse (h := hn)]; simp [he]
    simp [joinAt, he, front, port, stub, h, hv]

theorem ends_joinAt (u : ℕ) (a b : List ℕ) :
    ends (joinAt u a b) = (stub u a + stub u b) + far (port a + port b) := by
  simp only [ends, reverse_joinAt, front_joinAt, far, Multiset.map_add]; ac_rfl

/-- Turning an arm around exchanges its near and far ends but not its vertices
or internal edges. -/
def flipArm (f : ℕ → Bool) (a : List ℕ) := if f (a.headD 0) then a.reverse else a

def flipPort (f : ℕ → Bool) (p : ℕ × ℕ) := if f p.1 then p.swap else p

theorem perm_flipArm (f : ℕ → Bool) (a : List ℕ) : (flipArm f a).Perm a := by
  unfold flipArm; split <;> simp

@[simp] theorem links_flipArm (f : ℕ → Bool) (a : List ℕ) : links (flipArm f a) = links a := by
  unfold flipArm; split <;> simp

@[simp] theorem stub_flipArm (u : ℕ) (f : ℕ → Bool) (a : List ℕ) :
    stub u (flipArm f a) = stub u a := by unfold flipArm; split <;> simp [stub]

@[simp] theorem port_flipArm (f : ℕ → Bool) (a : List ℕ) :
    port (flipArm f a) = (port a).map (flipPort f) := by
  by_cases h : a = []
  · simp [h, flipArm, port]
  · have hn : a.reverse ≠ [] := by simpa
    have hd : a.headD 0 = a.head h := by cases a <;> simp_all
    rw [flipArm, hd]
    cases hf : f (a.head h) <;> simp [hf, port, h, hn, flipPort, Prod.swap]

private theorem perm_joinAt_flip (u : ℕ) (f : ℕ → Bool) (a b : List ℕ) :
    (joinAt u (flipArm f a) (flipArm f b)).Perm (joinAt u a b) := by
  apply List.Perm.append _ ((perm_flipArm f b).cons u)
  simpa using perm_flipArm f a

/-- The path words touching a given centre, assembled from pairs of arms. -/
def joined (u : ℕ) (D : List (List ℕ × List ℕ)) := D.map fun d => joinAt u d.1 d.2

def ports (D : List (List ℕ × List ℕ)) := bag (fun d => port d.1 + port d.2) D
def inner (D : List (List ℕ × List ℕ)) := bag (fun d => links d.1 + links d.2) D
def stubs (u : ℕ) (D : List (List ℕ × List ℕ)) := bag (fun d => stub u d.1 + stub u d.2) D

theorem links_joined (u : ℕ) (D : List (List ℕ × List ℕ)) :
    bag links (joined u D) = inner D + (near (ports D)).map (edge u) := by
  induction D with
  | nil => simp [joined, inner, ports]
  | cons d D ih =>
    simp only [joined, List.map_cons, bag_cons, links_joinAt, links_arm] at ih ⊢
    simp only [ports, inner, bag_cons, near, Multiset.map_add] at ih ⊢
    rw [ih]; ac_rfl

theorem ends_joined (u : ℕ) (D : List (List ℕ × List ℕ)) :
    bag ends (joined u D) = stubs u D + far (ports D) := by
  induction D with
  | nil => simp [joined, stubs, ports]
  | cons d D ih =>
    simp only [joined, List.map_cons, bag_cons, ends_joinAt] at ih ⊢
    simp only [ports, stubs, bag_cons, far, Multiset.map_add] at ih ⊢
    rw [ih]; ac_rfl

theorem eq_of_mem_stubs {v u : ℕ} {D : List (List ℕ × List ℕ)} (h : v ∈ stubs u D) : v = u := by
  obtain ⟨d, _, hd⟩ := mem_bag.mp h
  rcases Multiset.mem_add.mp hd with h | h
  · by_cases he : d.1 = [] <;> simp_all [stub]
  · by_cases he : d.2 = [] <;> simp_all [stub]

def turn (f : ℕ → Bool) (D : List (List ℕ × List ℕ)) :=
  D.map fun d => (flipArm f d.1, flipArm f d.2)

@[simp] theorem ports_turn (f : ℕ → Bool) (D : List (List ℕ × List ℕ)) :
    ports (turn f D) = (ports D).map (flipPort f) := by
  induction D with
  | nil => simp [ports, turn]
  | cons d D ih => simpa [ports, turn, Multiset.map_add] using ih

@[simp] theorem inner_turn (f : ℕ → Bool) (D : List (List ℕ × List ℕ)) :
    inner (turn f D) = inner D := by simp [inner, turn, bag, List.map_map, Function.comp_def]

@[simp] theorem stubs_turn (u : ℕ) (f : ℕ → Bool) (D : List (List ℕ × List ℕ)) :
    stubs u (turn f D) = stubs u D := by simp [stubs, turn, bag, List.map_map, Function.comp_def]

theorem valid_joined_turn {W : Finset ℕ} {u : ℕ} {D : List (List ℕ × List ℕ)}
    (h : ∀ l ∈ joined u D, Valid W l) (f : ℕ → Bool) :
    ∀ l ∈ joined u (turn f D), Valid W l := by
  intro l hl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hd
  exact valid_perm (perm_joinAt_flip u f d.1 d.2).symm
    (h _ (List.mem_map.mpr ⟨d, hd', rfl⟩))

theorem links_toFinset (l : List ℕ) : (links l).toFinset = edgesOf l := by
  match l with
  | [] | [_] => rfl
  | a :: b :: l =>
    change (({edge a b} : Multiset Edge) + links (b :: l)).toFinset = insert _ _
    rw [Multiset.toFinset_add, links_toFinset (b :: l)]; simp

end EG.PathPrep
