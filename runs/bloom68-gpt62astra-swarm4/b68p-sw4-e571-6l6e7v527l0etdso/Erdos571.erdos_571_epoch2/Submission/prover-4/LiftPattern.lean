import Submission.AnchoredDefs

/-! Subdivide every old edge with a private chain, and adjoin a root for each old color. -/

open SimpleGraph
open Erdos571.Lower (Pattern)
open Erdos571.Lower.Pattern (petal)

namespace Erdos571.Anchor

variable {R A B : Type}

private abbrev LVertex (R A B : Type) (h : ℕ) := (R ⊕ Bool) ⊕ (A ⊕ B × Fin h)
private abbrev LEdge (A B : Type) (h : ℕ) := (B × Fin (h+1)) ⊕ A

private def old {h : ℕ} : R ⊕ A → LVertex R A B h
  | .inl r => .inl (.inl r)
  | .inr a => .inr (.inl a)

private def pin {h : ℕ} (s : Bool) : LVertex R A B h := .inl (.inr s)
private def mid {h : ℕ} (b : B) (j : Fin h) : LVertex R A B h := .inr (.inr (b,j))

@[simp] private lemma old_inj {h : ℕ} (x y : R ⊕ A) :
    old (B := B) (h := h) x = old y ↔ x = y := by cases x <;> cases y <;> simp [old]

@[simp] private lemma old_ne_mid {h : ℕ} (x : R ⊕ A) (b : B) (j : Fin h) : old x ≠ mid b j := by
  cases x <;> simp [old, mid]

@[simp] private lemma mid_ne_old {h : ℕ} (x : R ⊕ A) (b : B) (j : Fin h) : mid b j ≠ old x :=
  (old_ne_mid x b j).symm

@[simp] private lemma pin_ne_old {h : ℕ} (s : Bool) (x : R ⊕ A) :
    pin (B := B) (h := h) s ≠ old x := by cases x <;> simp [pin, old]

@[simp] private lemma mid_eq_mid {h : ℕ} (b c : B) (i j : Fin h) :
    mid (R := R) (A := A) b i = mid c j ↔ b = c ∧ i = j := by simp [mid]

private lemma index_cases {h : ℕ} (i : Fin (h+2)) :
    i = 0 ∨ i = Fin.last (h+1) ∨ ∃ j : Fin h, i = j.castSucc.succ := by
  refine Fin.cases (Or.inl rfl) ?_ i
  exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun j => Or.inr (Or.inr ⟨j,rfl⟩))

private def node (D : Pattern R A B) (h : ℕ) (b : B) : Fin (h+2) → LVertex R A B h :=
  along (old (D.left b)) (old (D.right b)) (mid b)

@[simp] private lemma node_zero (D : Pattern R A B) (h : ℕ) (b : B) :
    node D h b 0 = old (D.left b) := rfl

@[simp] private lemma node_last (D : Pattern R A B) (h : ℕ) (b : B) :
    node D h b (Fin.last (h+1)) = old (D.right b) := by
  rw [← Fin.succ_last]
  simp only [node, along, Fin.cases_succ, Fin.lastCases_last]

@[simp] private lemma node_mid (D : Pattern R A B) (h : ℕ) (b : B) (j : Fin h) :
    node D h b j.castSucc.succ = mid b j := by simp [node, along]

private lemma node_inj (D : Pattern R A B) (h : ℕ) (b : B) : Function.Injective (node D h b) := by
  intro i j eq
  rcases index_cases i with rfl|rfl|⟨u,rfl⟩ <;> rcases index_cases j with rfl|rfl|⟨v,rfl⟩ <;>
    simp_all [D.simple b, (D.simple b).symm]

@[simp] private lemma pin_ne_node (D : Pattern R A B) (h : ℕ) (b : B) (s : Bool) (i : Fin (h+2)) :
    pin s ≠ node D h b i := by
  rcases index_cases i with rfl|rfl|⟨u,rfl⟩
  · rw [node_zero]; exact pin_ne_old s _
  · rw [node_last]; exact pin_ne_old s _
  · simp [pin, mid]

private lemma mid_owner (D : Pattern R A B) (h : ℕ) (b c : B) (u : Fin h) (i : Fin (h+2))
    (eq : mid b u = node D h c i) : b = c := by
  rcases index_cases i with rfl|rfl|⟨v,rfl⟩ <;> simp_all

private def segment (D : Pattern R A B) (h : ℕ) (b : B) (i : Fin (h+1)) : Sym2 (LVertex R A B h) :=
  s(node D h b i.castSucc, node D h b i.succ)

private lemma segment_zero (D : Pattern R A B) (b : B) (i : Fin 1) :
    segment D 0 b i = s(old (D.left b),old (D.right b)) := by
  have hi : i = 0 := Subsingleton.elim (α := Fin 1) ..
  subst i
  change s(node D 0 b 0, node D 0 b (Fin.last 1)) = _
  rw [node_zero, node_last]

private lemma segment_has_mid (D : Pattern R A B) (n : ℕ) (b : B) (i : Fin (n+1+1)) :
    ∃ j, mid b j ∈ segment D (n+1) b i := by
  induction i using Fin.lastCases with
  | last =>
    refine ⟨Fin.last n, Sym2.mem_iff.mpr (.inl ?_)⟩
    exact (node_mid D (n+1) b (Fin.last n)).symm
  | cast i => exact ⟨i, Sym2.mem_iff.mpr (.inr (node_mid D (n+1) b i).symm)⟩

private lemma segment_inj (D : Pattern R A B) (h : ℕ) :
    Function.Injective (fun e : B × Fin (h+1) => segment D h e.1 e.2) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  change segment D h b i = segment D h c j at eq
  have bc : b = c := by
    cases h with
    | zero =>
      apply D.distinct
      simpa only [segment_zero, Sym2.eq_iff, old_inj] using eq
    | succ n =>
      obtain ⟨u,hu⟩ := segment_has_mid D n b i
      rw [eq] at hu
      rcases Sym2.mem_iff.mp hu with hl|hr <;> exact mid_owner D _ b c u _ ‹_›
  subst c
  rcases Sym2.eq_iff.mp eq with ⟨hl,hr⟩|⟨hl,hr⟩
  · rw [Fin.castSucc_inj.mp (node_inj D h b hl)]
  · have e₁ := congrArg Fin.val (node_inj D h b hl)
    have e₂ := congrArg Fin.val (node_inj D h b hr)
    simp only [Fin.val_succ, Fin.val_castSucc] at e₁ e₂
    omega

private def liftLeft (D : Pattern R A B) (γ : Good D) (h : ℕ) : LEdge A B h → LVertex R A B h
  | .inl (b,i) => node D h b i.castSucc
  | .inr a => pin (γ.side (.inr a))

private def liftRight (D : Pattern R A B) (h : ℕ) : LEdge A B h → LVertex R A B h
  | .inl (b,i) => node D h b i.succ
  | .inr a => old (.inr a)

/-- Replace each edge by a length-`h+1` path and join every original nonroot to its color's anchor. -/
def liftPattern (D : Pattern R A B) (γ : Good D) (h : ℕ) :
    Pattern (R ⊕ Bool) (A ⊕ B × Fin h) ((B × Fin (h+1)) ⊕ A) where
  left := liftLeft D γ h
  right := liftRight D h
  simple := by
    rintro (⟨b,i⟩|a)
    · apply (node_inj D h b).ne
      intro hi
      have e := congrArg Fin.val hi
      simp at e
    · exact pin_ne_old (B := B) (h := h) (γ.side (.inr a)) (Sum.inr a : R ⊕ A)
  distinct := by
    rintro (⟨b,i⟩|a) (⟨c,j⟩|d) eq
    · exact congrArg Sum.inl (segment_inj D h eq)
    · rcases Sym2.eq_iff.mp eq with ⟨e,_⟩|⟨_,e⟩ <;> exact (pin_ne_node D h _ _ _ e.symm).elim
    · rcases Sym2.eq_iff.mp eq with ⟨e,_⟩|⟨e,_⟩ <;> exact (pin_ne_node D h _ _ _ e).elim
    · rcases Sym2.eq_iff.mp eq with ⟨_,hr⟩|⟨hl,_⟩
      · simpa [liftRight, old] using hr
      · exact (pin_ne_old (B := B) (h := h) _ (Sum.inr d : R ⊕ A) hl).elim
  rooted := by
    rintro (⟨b,i⟩|a)
    · cases h with
      | zero =>
        have hi : i = 0 := Subsingleton.elim (α := Fin 1) ..
        subst i
        change (∃ a, node D 0 b 0 = .inr a) ∨ ∃ a, node D 0 b (Fin.last 1) = .inr a
        rcases D.rooted b with ⟨a,ha⟩|⟨a,ha⟩
        · exact .inl ⟨.inl a, by simp [ha, old]⟩
        · exact .inr ⟨.inl a, by rw [node_last, ha]; rfl⟩
      | succ n =>
        obtain ⟨j,hj⟩ := segment_has_mid D n b i
        rcases Sym2.mem_iff.mp hj with hl|hr
        · exact .inl ⟨.inr (b,j), hl.symm⟩
        · exact .inr ⟨.inr (b,j), hr.symm⟩
    · exact .inr ⟨.inl a, rfl⟩

private def parityBit : ℕ → Bool
  | 0 => false
  | n+1 => !parityBit n

private def liftSide (D : Pattern R A B) (γ : Good D) (h : ℕ) : LVertex R A B h → Bool
  | .inl (.inl r) => parityBit (h+1) && γ.side (.inl r)
  | .inr (.inl a) => parityBit (h+1) && γ.side (.inr a)
  | .inl (.inr s) => !(parityBit (h+1) && s)
  | .inr (.inr (b,j)) => (parityBit (h+1) && γ.side (D.left b)) ^^ parityBit (j.val+1)

private lemma side_old (D : Pattern R A B) (γ : Good D) (h : ℕ) (x : R ⊕ A) :
    liftSide D γ h (old x) = (parityBit (h+1) && γ.side x) := by cases x <;> rfl

private lemma color_end (q x y : Bool) (hxy : x ≠ y) : (q && y) = ((q && x) ^^ q) := by
  cases q <;> cases x <;> cases y <;> simp_all

private lemma side_node (D : Pattern R A B) (γ : Good D) (h : ℕ) (b : B) (i : Fin (h+2)) :
    liftSide D γ h (node D h b i) = ((parityBit (h+1) && γ.side (D.left b)) ^^ parityBit i.val) := by
  rcases index_cases i with rfl|rfl|⟨j,rfl⟩
  · rw [node_zero, side_old]; exact (Bool.xor_false _).symm
  · rw [node_last, side_old]; exact color_end _ _ _ (γ.color_edge b)
  · rw [node_mid]; rfl

private lemma color_lift_edge (D : Pattern R A B) (γ : Good D) (h : ℕ) (e : LEdge A B h) :
    liftSide D γ h ((liftPattern D γ h).left e) ≠ liftSide D γ h ((liftPattern D γ h).right e) := by
  rcases e with ⟨b,i⟩|a
  · change liftSide D γ h (node D h b i.castSucc) ≠ liftSide D γ h (node D h b i.succ)
    rw [side_node, side_node, Fin.val_castSucc, Fin.val_succ]
    have flip (x y : Bool) : (x ^^ y) ≠ (x ^^ (!y)) := by cases x <;> cases y <;> decide
    exact flip _ _
  · change (!(parityBit (h+1) && γ.side (.inr a))) ≠ (parityBit (h+1) && γ.side (.inr a))
    cases parityBit (h+1) && γ.side (.inr a) <;> decide

-- A good pattern necessarily has an edge: the two specified colors cannot live in separate
-- isolated vertices in its first power. This avoids a nonemptiness typeclass on the lift.
private lemma edge_nonempty (D : Pattern R A B) (γ : Good D) : Nonempty B := by
  obtain ⟨a,ha⟩ := γ.both false
  obtain ⟨b,hb⟩ := γ.both true
  let u : Pattern.V R A (Fin 1) := .inr (0,a)
  let v : Pattern.V R A (Fin 1) := .inr (0,b)
  have hne : u ≠ v := by
    intro eq
    have ab : a = b := congrArg Prod.snd (Sum.inr.inj eq)
    subst b; simp_all
  obtain ⟨w,hw⟩ := (γ.connected 1 (by decide) u v).nonempty_neighborSet_left hne
  obtain ⟨⟨_,e⟩,_⟩ := ((fromEdgeSet_adj _).mp hw).1
  exact ⟨e⟩

private lemma lift_both (D : Pattern R A B) (γ : Good D) (h : ℕ) (s : Bool) :
    ∃ a, liftSide D γ h (.inr a) = s := by
  cases hp : parityBit (h+1) with
  | true =>
    obtain ⟨a,ha⟩ := γ.both s
    exact ⟨.inl a, by simp [liftSide, hp, ha]⟩
  | false =>
    cases s with
    | false =>
      obtain ⟨a,_⟩ := γ.both false
      exact ⟨.inl a, by simp [liftSide, hp]⟩
    | true =>
      have pos : 0 < h := by cases h <;> first | decide | contradiction | omega
      obtain ⟨b⟩ := edge_nonempty D γ
      refine ⟨.inr (b,⟨0,pos⟩), ?_⟩
      change ((parityBit (h+1) && γ.side (D.left b)) ^^ parityBit (0+1)) = true
      rw [hp]; rfl

private def core {T : Type} {h : ℕ} : Pattern.V R A T → Pattern.V (R ⊕ Bool) (A ⊕ B × Fin h) T
  | .inl r => .inl (.inl r)
  | .inr (i,a) => .inr (i,.inl a)

private lemma core_petal {T : Type} {h : ℕ} (i : T) (x : R ⊕ A) :
    core (B := B) (h := h) (petal i x) = petal i (old x) := by cases x <;> rfl

-- To establish a symmetric relation on every adjacency of a power, it suffices to check the
-- enumerated oriented edges in each petal.
private lemma power_edges (D : Pattern R A B) (t : ℕ) (rel : Pattern.V R A (Fin t) → _ → Prop)
    (sym : ∀ {x y}, rel x y → rel y x)
    (edge : ∀ i b, rel (petal i (D.left b)) (petal i (D.right b)))
    {u v} (huv : (D.power t).Adj u v) : rel u v := by
  obtain ⟨⟨i,b⟩,eq⟩ := ((fromEdgeSet_adj _).mp huv).1
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge i b
  · exact sym (edge i b)

private lemma reachable_node (D : Pattern R A B) (γ : Good D) (h t : ℕ) (i : Fin t) (b : B)
    (j : Fin (h+2)) : ((liftPattern D γ h).power t).Reachable
      (petal i (old (D.left b))) (petal i (node D h b j)) := by
  induction j using Fin.induction with
  | zero => exact .rfl
  | succ j ih => exact ih.trans (((liftPattern D γ h).power_adj t i (.inl (b,j))).reachable)

private lemma lift_connected (D : Pattern R A B) (γ : Good D) (h t : ℕ) (ht : 0 < t) :
    ((liftPattern D γ h).power t).Preconnected := by
  let H := (liftPattern D γ h).power t
  have edgeLift (u v : Pattern.V R A (Fin t)) (huv : (D.power t).Adj u v) : H.Reachable (core u) (core v) := by
    apply power_edges D t (fun x y => H.Reachable (core x) (core y)) (fun q => q.symm) ?_ huv
    intro i b
    rw [core_petal, core_petal, ← node_last D h b]
    exact reachable_node D γ h t i b _
  have coreConn (u v : Pattern.V R A (Fin t)) : H.Reachable (core u) (core v) := by
    obtain ⟨p⟩ := γ.connected t ht u v
    induction p with
    | nil => exact .rfl
    | cons huv _ ih => exact (edgeLift _ _ huv).trans ih
  have cover (x : Pattern.V (R ⊕ Bool) (A ⊕ B × Fin h) (Fin t)) : ∃ u, H.Reachable x (core u) := by
    rcases x with (r|s)|⟨i,a|⟨b,j⟩⟩
    · exact ⟨.inl r, .rfl⟩
    · obtain ⟨a,ha⟩ := γ.both s
      let i₀ : Fin t := ⟨0,ht⟩
      have adj := (liftPattern D γ h).power_adj t i₀ (.inr a)
      change H.Adj (.inl (.inr (γ.side (.inr a)))) (.inr (i₀,.inl a)) at adj
      rw [ha] at adj
      exact ⟨.inr (i₀,a), adj.reachable⟩
    · exact ⟨.inr (i,a), .rfl⟩
    · have rch := reachable_node D γ h t i b j.castSucc.succ
      rw [node_mid] at rch
      exact ⟨petal i (D.left b), by rw [core_petal]; exact rch.symm⟩
  intro x y
  obtain ⟨u,hxu⟩ := cover x
  obtain ⟨v,hyv⟩ := cover y
  exact hxu.trans ((coreConn u v).trans hyv.symm)

/-- The anchored subdivision is good for every number of private interior vertices, including zero. -/
def liftPattern_good (D : Pattern R A B) (γ : Good D) (h : ℕ) : Good (liftPattern D γ h) where
  side := liftSide D γ h
  color_edge := color_lift_edge D γ h
  both := lift_both D γ h
  connected := lift_connected D γ h

-- Regroup a vertex of a power by its role in a routed model. In particular the two
-- anchors stay singletons across petals, while an interior is private to `(i,b)`.
private def reorder {T : Type} {h : ℕ} :
    Pattern.V (R ⊕ Bool) (A ⊕ B × Fin h) T ≃ ModelV (Pattern.V R A T) (T × B) h where
  toFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr s) => .inr (.inl s)
    | .inr (i,.inl a) => .inl (.inr (i,a))
    | .inr (i,.inr (b,j)) => .inr (.inr ((i,b),j))
  invFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr (i,a)) => .inr (i,.inl a)
    | .inr (.inl s) => .inl (.inr s)
    | .inr (.inr ((i,b),j)) => .inr (i,.inr (b,j))
  left_inv := by rintro ((r|s)|⟨i,a|⟨b,j⟩⟩) <;> rfl
  right_inv := by rintro ((r|⟨i,a⟩)|(s|⟨⟨i,b⟩,j⟩)) <;> rfl

private lemma reorder_old {T : Type} {h : ℕ} (i : T) (x : R ⊕ A) :
    reorder (B := B) (h := h) (petal i (old x)) = .inl (petal i x) := by cases x <;> rfl

private lemma reorder_node {T : Type} (D : Pattern R A B) (h : ℕ) (i : T) (b : B) (j : Fin (h+2)) :
    reorder (petal i (node D h b j)) = mNode (pLeft D) (pRight D) (i,b) j := by
  rcases index_cases j with rfl|rfl|⟨u,rfl⟩
  · rw [node_zero, reorder_old]; rfl
  · rw [node_last, reorder_old, ← Fin.succ_last]
    simp only [mNode, along, Fin.cases_succ, Fin.lastCases_last, pRight]
  · rw [node_mid]
    simp only [mNode, along, Fin.cases_succ, Fin.lastCases_castSucc]; rfl

/-- An anchored routing model for an old power gives a (not necessarily induced) copy
of the corresponding lifted power. This also holds for the zeroth power. -/
theorem liftPattern_contained (D : Pattern R A B) (γ : Good D) (h t : ℕ) {V : Type} (G : SimpleGraph V)
    (hm : Model G h (pLeft D (T := Fin t)) (pRight D (T := Fin t)) (pSide (T := Fin t) γ.side)) :
    (liftPattern D γ h).power t ⊑ G := by
  obtain ⟨f,ha,hw⟩ := hm
  let g : Pattern.V (R ⊕ Bool) (A ⊕ B × Fin h) (Fin t) ↪ V := reorder.toEmbedding.trans f
  refine ⟨⟨⟨g, ?_⟩, g.injective⟩⟩
  intro u v huv
  apply power_edges (liftPattern D γ h) t (fun x y => G.Adj (g x) (g y)) (fun q => q.symm) ?_ huv
  rintro i (⟨b,j⟩|a)
  · change G.Adj (f (reorder (petal i (node D h b j.castSucc)))) (f (reorder (petal i (node D h b j.succ))))
    rw [reorder_node, reorder_node]
    exact hw (i,b) j
  · exact ha (.inr (i,a))

end Erdos571.Anchor
