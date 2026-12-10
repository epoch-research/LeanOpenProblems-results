import Submission.PathDefs

namespace E571.Routing
open SimpleGraph
open scoped Classical
noncomputable section

/-- Old left vertices and private alternating junctions have different tickets. -/
abbrev Ticket (S : Shape) (j : ℕ) := S.V ⊕ (S.E × Fin (j+1))

/-- Names of all the tree vertices we reserve. `arm e d` is `d+1` levels
below the child assigned to `dst e`. -/
inductive Twig (S : Shape) (i j : ℕ)
  | hub | child (v : S.V) | arm (e : S.E) (d : Fin i)
  | pole | leaf (u : Ticket S j)
  deriving Fintype

abbrev Core (S : Shape) (i j : ℕ) := Unit ⊕ (Ticket S j ⊕ Twig S i j)

inductive Letter (S : Shape) (j : ℕ)
  | b | p | vertex (v : S.V) | edge (e : S.E) | ticket (u : Ticket S j)
  deriving Fintype

def width (S : Shape) (j : ℕ) := Fintype.card (Letter S j)

variable {S : Shape} {l i j : ℕ}

def tree (u : Twig S i j) : Core S i j := .inr (.inr u)
def row (u : Ticket S j) : Core S i j := .inr (.inl u)
def center : Core S i j := .inl ()

/-- In reverse-word notation the long common prefix is at the *right*. -/
private def bw (S : Shape) (j B : ℕ) : List (Letter S j) := List.replicate B .b
private def pw (S : Shape) (j L : ℕ) : List (Letter S j) := .p :: List.replicate L .p
private def word (B L : ℕ) : Twig S i j → List (Letter S j)
  | .hub => bw S j B
  | .child v => .vertex v :: bw S j B
  | .arm e d => .edge e :: (List.replicate d.val (.edge e) ++ .vertex (S.dst e) :: bw S j B)
  | .pole => pw S j L
  | .leaf u => .ticket u :: pw S j L

private theorem word_inj (B L : ℕ) : Function.Injective (word (S := S) (i := i) (j := j) B L) := by
  intro a b h
  have hlen := congrArg List.length h
  cases a <;> cases b <;> cases B <;>
    simp_all [word, bw, pw, List.replicate_succ, Fin.ext_iff]

private theorem word_bound (hl : 2 ≤ l) (hi : i < l) (u : Twig S i j) :
    (word (l-i-1) (l-2) u).length ≤ l := by
  cases u with
  | arm e d => have := d.isLt; simp [word, bw]; omega
  | _ => simp [word, bw, pw]; omega

private def digit (S : Shape) (j : ℕ) : Letter S j ≃ Fin (width S j) := Fintype.equivFin _

private def node (hl : 2 ≤ l) (hi : i < l) (u : Twig S i j) : Node (width S j) l :=
  ⟨(word (l-i-1) (l-2) u).map (digit S j), by simpa using word_bound hl hi u⟩

private theorem node_inj (hl : 2 ≤ l) (hi : i < l) :
    Function.Injective (node (S := S) (j := j) hl hi) := fun _ _ h =>
  word_inj _ _ (List.map_injective_iff.mpr (digit S j).injective (congrArg Subtype.val h))

/-- Position `d` on the descending arm, including the old endpoint at zero. -/
def armAt (e : S.E) (d : ℕ) (hd : d ≤ i) : Twig S i j :=
  match d with
  | 0 => .child (S.dst e)
  | d+1 => .arm e ⟨d,by omega⟩

private theorem word_arm (B L : ℕ) (e : S.E) (d : ℕ) (hd : d ≤ i) :
    word B L (armAt (j := j) e d hd) =
    List.replicate d (.edge e) ++ .vertex (S.dst e) :: bw S j B := by
  cases d <;> simp [armAt, word, List.replicate_succ]

/-- Interface to the reserved fan vertices. It does not depend on how
large a multiplicity will later be needed for choosing the rich paths. -/
structure Layout (S : Shape) (l i j M : ℕ) {W : Type} (G : SimpleGraph W) where
  put : Core S i j ↪ W
  row_adj : ∀ u, G.Adj (put center) (put (row u))
  child_adj : ∀ v, G.Adj (put (tree .hub)) (put (tree (.child v)))
  leaf_adj : ∀ u, G.Adj (put (tree .pole)) (put (tree (.leaf u)))
  arm_adj : ∀ e d (h : d < i), G.Adj (put (tree (armAt e d h.le)))
    (put (tree (armAt e (d+1) h)))
  rich_arm : ∀ u e, Rich G l M (put (row u)) (put (tree (armAt e i le_rfl)))
  rich_leaf : ∀ u v, Rich G l M (put (row u)) (put (tree (.leaf v)))

theorem layout_of_fan {M : ℕ} {W : Type} {G : SimpleGraph W} (hl : 2 ≤ l) (hi : i < l)
    (hf : Fan G l M (width S j)) : Nonempty (Layout S l i j M G) := by
  obtain ⟨f,hrow,hedge,hrich⟩ := hf
  let m := width S j
  let idx (u : Ticket S j) := digit S j (.ticket u)
  let g : Core S i j → Unit ⊕ (Fin m ⊕ Node m l) :=
    Sum.map id (Sum.map idx (node hl hi))
  have hidx : Function.Injective idx := fun _ _ h => Letter.ticket.inj ((digit S j).injective h)
  have hg : Function.Injective g := Function.Injective.sumMap Function.injective_id
    (Function.Injective.sumMap hidx (node_inj hl hi))
  let P := (⟨g,hg⟩ : Core S i j ↪ _).trans f
  have adj (u v : Twig S i j) (c : Letter S j)
      (h : word (l-i-1) (l-2) v = c :: word (l-i-1) (l-2) u) :
      G.Adj (P (tree u)) (P (tree v)) := by
    have hv : (node hl hi v).val = digit S j c :: (node hl hi u).val := by
      simp only [node, h, List.map_cons]
    have hlt : (node hl hi u).val.length < l := by
      have hb := (node hl hi v).property; rw [hv, List.length_cons] at hb; omega
    have eq : (⟨digit S j c :: (node hl hi u).val, by simpa using hlt⟩ : Node m l) = node hl hi v :=
      Subtype.ext hv.symm
    change G.Adj (f (.inr (.inr (node hl hi u)))) (f (.inr (.inr (node hl hi v))))
    simpa only [eq] using hedge (node hl hi u) (digit S j c) hlt
  refine ⟨⟨P,fun u => hrow (idx u),fun v => adj _ _ (.vertex v) rfl,
    fun u => adj _ _ (.ticket u) rfl,?_,?_,?_⟩⟩
  · intro e d hd
    apply adj _ _ (.edge e)
    simp only [word_arm, List.replicate_succ, List.cons_append]
  · intro u e
    apply hrich (idx u) (node hl hi (armAt e i le_rfl))
    simp [node, word_arm, bw]; omega
  · intro u v
    apply hrich (idx u) (node hl hi (.leaf v : Twig S i j))
    simp [node, word, pw]; omega

/-- Counting from the true end removes the quotient parity from the arm:
segment zero always starts at its leaf. -/
def alternate (h : ℕ) (u : Ticket S j) : Core S i j :=
  if h % 2 = 0 then tree (.leaf u) else row u

def apex : Bool → Core S i j
  | true => tree .hub
  | false => if j % 2 = 0 then tree .pole else center

def old (v : S.V) : Core S i j :=
  if S.color v then tree (.child v) else alternate j (.inl v)

def ticketAt (e : S.E) (q : Fin (j+1)) : Ticket S j :=
  if q.val = j then .inl (S.src e) else .inr (e,q)

def junction (e : S.E) (q : Fin (j+1)) : Core S i j :=
  if q.val = 0 then tree (armAt e i le_rfl) else alternate q.val (ticketAt e q)

@[simp] theorem junction_zero (e : S.E) : junction (i := i) e (0 : Fin (j+1)) =
    tree (armAt e i le_rfl) := by simp [junction]

theorem junction_last (hj : 0 < j) (e : S.E) : junction (i := i) e (Fin.last j) = old (S.src e) := by
  simp [junction, old, ticketAt, Fin.val_last, hj.ne', S.src_color]

variable {M : ℕ} {W : Type} {G : SimpleGraph W}

theorem Layout.apex_adj (T : Layout S l i j M G) (v : S.V) :
    G.Adj (T.put (apex (S.color v))) (T.put (old v)) := by
  cases hc : S.color v with
  | true => simpa [apex, old, hc] using T.child_adj v
  | false =>
    by_cases h : j % 2 = 0
    · simpa [apex, old, alternate, hc, h] using T.leaf_adj (.inl v)
    · simpa [apex, old, alternate, hc, h] using T.row_adj (.inl v)

private theorem rich_reverse {x y : W} (hr : Rich G l M x y) : Rich G l M y x := by
  obtain ⟨p,hp,hdis⟩ := hr
  refine ⟨fun a r => p a r.rev, fun a => ⟨⟨(hp a).1.1.comp Fin.rev_injective,?_⟩,?_,?_⟩,?_⟩
  · intro r; simpa only [Fin.rev_succ, Fin.rev_castSucc] using ((hp a).1.2 r.rev).symm
  · simpa using (hp a).2.2
  · simpa using (hp a).2.1
  · intro a b hab r s hr₀ hrl
    apply hdis a b hab r.rev s.rev
    · exact fun h => hrl (by simpa using congrArg Fin.rev h)
    · exact fun h => hr₀ (by simpa using congrArg Fin.rev h)

theorem Layout.rich_step (T : Layout S l i j M G) (e : S.E) (q : Fin j) :
    Rich G l M (T.put (junction e q.castSucc)) (T.put (junction e q.succ)) := by
  have hs : q.val+1 ≠ 0 := by omega
  simp only [junction, Fin.val_castSucc, Fin.val_succ, hs, if_false]
  by_cases hz : q.val = 0
  · simp only [hz, if_true, alternate, Nat.zero_add, Nat.reduceMod, one_ne_zero, if_false]
    exact rich_reverse (T.rich_arm _ _)
  · simp only [hz, if_false, alternate]
    by_cases h : q.val % 2 = 0
    · simp only [h, if_true, show (q.val+1)%2 ≠ 0 by omega, if_false]
      exact rich_reverse (T.rich_leaf _ _)
    · simp only [h, if_false, show (q.val+1)%2 = 0 by omega, if_true]
      exact T.rich_leaf _ _

end
end E571.Routing
