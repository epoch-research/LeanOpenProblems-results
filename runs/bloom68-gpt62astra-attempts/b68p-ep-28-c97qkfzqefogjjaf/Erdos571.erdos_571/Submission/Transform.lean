import Submission.Frame

/-!
# Rooted subdivision with two anchors

`k` always counts **internal vertices**, so the replacement path has `k+1`
edges. Both new roots are retained; only old **free** vertices receive a
short edge in the rooted template.
-/

namespace E571

/-- One edge, rooted at its false endpoint. -/
def base : Template where
  R := Unit
  U := Unit
  E := Unit
  color := Sum.elim (fun _ => false) (fun _ => true)
  src _ := .inl ()
  dst _ := .inr ()
  src_color _ := rfl
  dst_color _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  touched _ := Or.inr ⟨(), rfl⟩

@[simp] theorem base_nu : Fintype.card base.U = 1 := Fintype.card_unit
@[simp] theorem base_ne : Fintype.card base.E = 1 := Fintype.card_unit

private theorem other_bool {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- A vertex of degree at least `t` supports the rooted star in either coloring. -/
theorem base_mount_of_degree (t : ℕ) {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (c : W → Bool) (hc : ∀ v w, G.Adj v w → c v ≠ c w)
    (w : W) (hw : t ≤ G.degree w) : (base.power t).Mount G c := by
  obtain ⟨g⟩ : Nonempty (Fin t ↪ G.neighborSet w) :=
    Function.Embedding.nonempty_of_card_le (by simpa [G.card_neighborSet_eq_degree] using hw)
  let f : (base.power t).V → W := Sum.elim (fun _ => w) (fun p => (g p.1).val)
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
    · rfl
    · exact False.elim ((G.ne_of_adj (g j).property) h)
    · exact False.elim ((G.ne_of_adj (g i).property) h.symm)
    · have hij : i = j := g.injective (Subtype.ext h)
      subst j
      rfl
  refine ⟨⟨f,hf⟩, c w, ?_, ?_⟩
  · rintro (r | ⟨i,u⟩)
    · change c w = (false ^^ c w)
      simp
    · change c (g i).val = (true ^^ c w)
      simpa using other_bool (hc _ _ (g i).property)
  · rintro ⟨i,e⟩
    exact (g i).property

/-- The star-free bound follows from summing degrees; no lower bound on the
order of the host is needed. -/
theorem base_upper (t : ℕ) (ht : 0 < t) : (base.power t).Upper 0 := by
  classical
  refine ⟨t, by exact_mod_cast ht, ?_⟩
  intro W _ G c hc hm
  have hd (w : W) : G.degree w ≤ t := le_of_not_ge fun h => hm (base_mount_of_degree t G c hc w h)
  have hs : 2 * G.edgeFinset.card ≤ Fintype.card W * t := calc
    2 * G.edgeFinset.card = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : W, t := Finset.sum_le_sum fun v _ => hd v
    _ = Fintype.card W * t := by simp
  have h : G.edgeFinset.card ≤ t * Fintype.card W := by rw [Nat.mul_comm]; omega
  simpa using (show (G.edgeFinset.card : ℝ) ≤ (t : ℝ) * Fintype.card W by exact_mod_cast h)

namespace Transform

/-- Color at the given distance along a path whose initial color is false. -/
def alt : ℕ → Bool
  | 0 => false
  | i+1 => !(alt i)

/-- Old false vertices start paths, old true vertices end them. -/
def oldColor (k : ℕ) (b : Bool) : Bool := if b then alt (k+1) else false

abbrev Root (P : Template) := P.R ⊕ Bool
abbrev Free (P : Template) (k : ℕ) := P.U ⊕ (P.E × Fin k)
abbrev Vertex (P : Template) (k : ℕ) := Root P ⊕ Free P k
abbrev Edge (P : Template) (k : ℕ) := (P.E × Fin (k+1)) ⊕ P.U

def old (P : Template) (k : ℕ) : P.R ⊕ P.U → Vertex P k
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

def apex (P : Template) (k : ℕ) (a : Bool) : Vertex P k := .inl (.inr a)

def inner (P : Template) (k : ℕ) (e : P.E) (j : Fin k) : Vertex P k := .inr (.inr (e,j))

def color (P : Template) (k : ℕ) : Vertex P k → Bool
  | .inl (.inl r) => oldColor k (P.color (.inl r))
  | .inl (.inr a) => !(oldColor k a)
  | .inr (.inl u) => oldColor k (P.color (.inr u))
  | .inr (.inr (_,j)) => alt (j.val+1)

@[simp] theorem color_old (P : Template) (k : ℕ) (v : P.R ⊕ P.U) :
    color P k (old P k v) = oldColor k (P.color v) := by cases v <;> rfl

def slot (P : Template) (k : ℕ) (e : P.E) : ℕ → Vertex P k
  | 0 => old P k (P.src e)
  | j+1 => if h : j < k then inner P k e ⟨j,h⟩ else old P k (P.dst e)

@[simp] theorem color_slot (P : Template) (k : ℕ) (e : P.E) (i : ℕ) (hi : i ≤ k+1) :
    color P k (slot P k e i) = alt i := by
  cases i with
  | zero => simp [slot, P.src_color, oldColor, alt]
  | succ j =>
    by_cases hj : j < k
    · simp [slot, hj, inner, color]
    · have : j = k := by omega
      subst j
      simp [slot, P.dst_color, oldColor]

/-- Unordered short links and forward-directed consecutive segments, before
putting their false endpoint first. -/
def raw (P : Template) (k : ℕ) : Edge P k → Vertex P k × Vertex P k
  | .inl (e,i) => (slot P k e i.val, slot P k e (i.val+1))
  | .inr u => (apex P k (P.color (.inr u)), old P k (.inr u))

def ordered {X : Type} (c : X → Bool) (p : X × X) : X × X :=
  if c p.1 then p.swap else p

private theorem raw_colors (P : Template) (k : ℕ) (d : Edge P k) :
    color P k (raw P k d).2 = !(color P k (raw P k d).1) := by
  rcases d with ⟨e,i⟩ | u
  · have hi := i.isLt
    simp only [raw, color_slot _ _ _ _ (show i.val ≤ k+1 by omega),
      color_slot _ _ _ _ (show i.val+1 ≤ k+1 by omega), alt]
  · simp [raw, apex, old, color]

private theorem ordered_colors {X : Type} (c : X → Bool) (p : X × X) (h : c p.2 = !(c p.1)) :
    c (ordered c p).1 = false ∧ c (ordered c p).2 = true := by
  cases ha : c p.1 <;> simp [ordered, ha, h]

private theorem ordered_eq {X : Type} (c : X → Bool) (p q : X × X)
    (h : ordered c p = ordered c q) : p = q ∨ p = q.swap := by
  obtain ⟨a,b⟩ := p
  obtain ⟨v,w⟩ := q
  cases ha : c a <;> cases hv : c v <;> simp_all [ordered, Prod.ext_iff]

/-- The path layer is independent of the original edge. It distinguishes the
forward direction of every segment, even if we reversed it for coloring. -/
private def layer (P : Template) (k : ℕ) : Vertex P k → ℕ
  | .inl (.inl r) => if P.color (.inl r) then k+1 else 0
  | .inr (.inl u) => if P.color (.inr u) then k+1 else 0
  | .inl (.inr _) => 0
  | .inr (.inr (_,j)) => j.val+1

private theorem layer_old (P : Template) (k : ℕ) (v : P.R ⊕ P.U) :
    layer P k (old P k v) = (if P.color v then k+1 else 0) := by cases v <;> rfl

private theorem layer_slot (P : Template) (k : ℕ) (e : P.E) (i : ℕ) (hi : i ≤ k+1) :
    layer P k (slot P k e i) = i := by
  cases i with
  | zero => simp [slot, layer_old, P.src_color]
  | succ j =>
    by_cases hj : j < k
    · simp [slot, hj, inner, layer]
    · have : j = k := by omega
      subst j
      simp [slot, layer_old, P.dst_color]

private theorem old_injective (P : Template) (k : ℕ) : Function.Injective (old P k) := by
  rintro (r|u) (s|v) h <;> simp_all [old]

private theorem slot_ne_apex (P : Template) (k : ℕ) (e : P.E) (i : ℕ) (a : Bool) :
    slot P k e i ≠ apex P k a := by
  have ho (v : P.R ⊕ P.U) : old P k v ≠ apex P k a := by cases v <;> simp [old, apex]
  cases i with
  | zero => exact ho _
  | succ j =>
    by_cases h : j < k
    · simp [slot, h, inner, apex]
    · simpa [slot, h] using ho (P.dst e)

private theorem segment_simple (P : Template) (k : ℕ) (p q : P.E × Fin (k+1))
    (h : raw P k (.inl p) = raw P k (.inl q)) : p = q := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  have h₁ : slot P k e i.val = slot P k f j.val := congrArg Prod.fst h
  have h₂ : slot P k e (i.val+1) = slot P k f (j.val+1) := congrArg Prod.snd h
  have hi := i.isLt
  have hj := j.isLt
  have hij := congrArg (layer P k) h₁
  simp (disch := omega) only [layer_slot] at hij
  obtain rfl : i = j := Fin.ext hij
  suffices hef : e = f by simp [hef]
  obtain ⟨i,hi⟩ := i
  cases i with
  | zero =>
    cases k with
    | zero =>
      apply P.simple
      exact Prod.ext (old_injective P 0 h₁) (old_injective P 0 h₂)
    | succ k => simpa [slot, inner] using h₂
  | succ i =>
    have hlt : i < k := by omega
    simpa [slot, hlt, inner] using h₁

private theorem segment_ne_reverse (P : Template) (k : ℕ) (p q : P.E × Fin (k+1)) :
    raw P k (.inl p) ≠ (raw P k (.inl q)).swap := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  intro h
  have h₁ : slot P k e i.val = slot P k f (j.val+1) := congrArg Prod.fst h
  have h₂ : slot P k e (i.val+1) = slot P k f j.val := congrArg Prod.snd h
  have hi := i.isLt
  have hj := j.isLt
  have h₃ := congrArg (layer P k) h₁
  have h₄ := congrArg (layer P k) h₂
  simp (disch := omega) only [layer_slot] at h₃ h₄
  omega

private theorem segment_ne_link (P : Template) (k : ℕ) (p : P.E × Fin (k+1)) (u : P.U) :
    ordered (color P k) (raw P k (.inl p)) ≠ ordered (color P k) (raw P k (.inr u)) := by
  intro h
  rcases ordered_eq _ _ _ h with h | h
  · exact slot_ne_apex P k p.1 p.2.val _ (congrArg Prod.fst h)
  · exact slot_ne_apex P k p.1 (p.2.val+1) _ (congrArg Prod.snd h)

private theorem edges_simple (P : Template) (k : ℕ) :
    Function.Injective (fun d => ordered (color P k) (raw P k d)) := by
  rintro (p|u) (q|v) h
  · rcases ordered_eq _ _ _ h with h | h
    · exact congrArg Sum.inl (segment_simple _ _ _ _ h)
    · exact False.elim (segment_ne_reverse _ _ _ _ h)
  · exact False.elim (segment_ne_link _ _ _ _ h)
  · exact False.elim (segment_ne_link _ _ _ _ h.symm)
  · rcases ordered_eq _ _ _ h with h | h
    · simpa [raw, old] using congrArg Prod.snd h
    · have hn := congrArg Prod.fst h
      simp [raw, old, apex] at hn

private def touched {P : Template} {k : ℕ} (p : Vertex P k × Vertex P k) : Prop :=
  (∃ u, p.1 = .inr u) ∨ (∃ u, p.2 = .inr u)

private theorem raw_touched (P : Template) (k : ℕ) (d : Edge P k) : touched (raw P k d) := by
  rcases d with ⟨e,⟨i,hi⟩⟩ | u
  · cases i with
    | zero =>
      cases k with
      | zero =>
        rcases P.touched e with ⟨u,hu⟩ | ⟨u,hu⟩
        · exact Or.inl ⟨.inl u, by simp [raw, slot, hu, old]⟩
        · exact Or.inr ⟨.inl u, by simp [raw, slot, hu, old]⟩
      | succ k => exact Or.inr ⟨.inr (e,⟨0,by omega⟩), by simp [raw, slot, inner]⟩
    | succ i =>
      have h : i < k := by omega
      exact Or.inl ⟨.inr (e,⟨i,h⟩), by simp [raw, slot, h, inner]⟩
  · exact Or.inr ⟨.inl u, rfl⟩

private theorem ordered_touched (P : Template) (k : ℕ) (d : Edge P k) :
    touched (ordered (color P k) (raw P k d)) := by
  have h := raw_touched P k d
  unfold ordered
  split
  · exact h.symm
  · exact h

end Transform

open Transform in
/-- Internally disjoint subdivisions plus one short link for each old free vertex.
`src` and `dst` are always in color order rather than path traversal order. -/
def transform (P : Template) (k : ℕ) : Template where
  R := Root P
  U := Free P k
  E := Edge P k
  color := color P k
  src d := (ordered (color P k) (raw P k d)).1
  dst d := (ordered (color P k) (raw P k d)).2
  src_color d := (ordered_colors _ _ (raw_colors P k d)).1
  dst_color d := (ordered_colors _ _ (raw_colors P k d)).2
  simple := edges_simple P k
  touched := ordered_touched P k

@[simp] theorem transform_nr (P : Template) (k : ℕ) :
    Fintype.card (transform P k).R = Fintype.card P.R + 2 := by
  change Fintype.card (P.R ⊕ Bool) = _
  simp

@[simp] theorem transform_nu (P : Template) (k : ℕ) :
    Fintype.card (transform P k).U = k * Fintype.card P.E + Fintype.card P.U := by
  change Fintype.card (P.U ⊕ (P.E × Fin k)) = _
  simp [Nat.mul_comm, Nat.add_comm]

@[simp] theorem transform_ne (P : Template) (k : ℕ) :
    Fintype.card (transform P k).E = (k+1) * Fintype.card P.E + Fintype.card P.U := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.U) = _
  simp [Nat.mul_comm]

theorem transform_ne_eq_nu_add_ne (P : Template) (k : ℕ) :
    Fintype.card (transform P k).E = Fintype.card (transform P k).U + Fintype.card P.E := by
  simp [Nat.add_mul, Nat.add_right_comm]

namespace Transform

/-- Colors on the *whole* anchored realization, including the links at old
roots that will not be required in the transformed power. -/
def portColor (S : Shape) (k : ℕ) : S.Port k → Bool
  | .inl a => !(oldColor k a)
  | .inr (.inl v) => oldColor k (S.color v)
  | .inr (.inr (_,j)) => alt (j.val+1)

private theorem not_xor (a b : Bool) : ((!a) ^^ b) = !(a ^^ b) := by
  cases a <;> cases b <;> rfl

/-- Even for disconnected shapes, one original edge determines the relative
colors of the apices. Their incident stars then synchronize *all* the paths
and old vertices, including isolated old vertices. -/
theorem color_ports (S : Shape) (k : ℕ) (hE : Nonempty S.E) {W : Type}
    (G : SimpleGraph W) (c : W → Bool) (hc : ∀ v w, G.Adj v w → c v ≠ c w)
    (f : S.Port k ↪ W)
    (links : ∀ v, G.Adj (f (.inl (S.color v))) (f (.inr (.inl v))))
    (paths : ∀ e (j : ℕ), j ≤ k → G.Adj (f (S.slot k e j)) (f (S.slot k e (j+1))))
    (v : S.Port k) : c (f v) = (portColor S k v ^^ !(c (f (.inl false)))) := by
  let b := !(c (f (.inl false)))
  change c (f v) = (portColor S k v ^^ b)
  have ho (u : S.V) : c (f (.inr (.inl u))) = !(c (f (.inl (S.color u)))) :=
    other_bool (hc _ _ (links u))
  have walk (e : S.E) (j : ℕ) (hj : j ≤ k+1) :
      c (f (S.slot k e j)) = (alt j ^^ b) := by
    induction j with
    | zero => simpa [Shape.slot, alt, b, S.src_color] using ho (S.src e)
    | succ j ih =>
      have hh := other_bool (hc _ _ (paths e j (by omega)))
      rw [ih (by omega)] at hh
      simpa only [alt, not_xor] using hh
  have side (a : Bool) : (!(c (f (.inl a)))) = (oldColor k a ^^ b) := by
    cases a with
    | false => simp [oldColor, b]
    | true =>
      obtain ⟨e⟩ := hE
      simpa [Shape.slot, ho, S.dst_color, oldColor] using walk e (k+1) le_rfl
  rcases v with a | (u | ⟨e,j⟩)
  · simpa only [portColor, not_xor, Bool.not_not] using congrArg Bool.not (side a)
  · exact (ho u).trans (side _)
  · simpa [portColor, Shape.slot, j.isLt] using walk e (j.val+1) (by omega)

/-- Copy indices are attached to the old free vertices and to the private
edge interiors, but not to the two new apices or any old root. -/
def toPort (P : Template) (k t : ℕ) : ((transform P k).power t).V ≃ (P.power t).Port k where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr a) => .inl a
    | .inr (i,.inl u) => .inr (.inl (.inr (i,u)))
    | .inr (i,.inr (e,j)) => .inr (.inr ((i,e),j))
  invFun
    | .inl a => .inl (.inr a)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr (i,u))) => .inr (i,.inl u)
    | .inr (.inr ((i,e),j)) => .inr (i,.inr (e,j))
  left_inv := by rintro ((r|a)|⟨i,(u|⟨e,j⟩)⟩) <;> rfl
  right_inv := by rintro (a|((r|⟨i,u⟩)|⟨⟨i,e⟩,j⟩)) <;> rfl

@[simp] theorem color_toPort (P : Template) (k t : ℕ) (v : ((transform P k).power t).V) :
    portColor (P.power t) k (toPort P k t v) = ((transform P k).power t).color v := by
  rcases v with (r|a)|⟨i,(u|⟨e,j⟩)⟩ <;> rfl

@[simp] theorem toPort_old (P : Template) (k t : ℕ) (i : Fin t) (v : P.R ⊕ P.U) :
    toPort P k t ((transform P k).atCopy i (old P k v)) = .inr (.inl (P.atCopy i v)) := by
  cases v <;> rfl

@[simp] theorem toPort_apex (P : Template) (k t : ℕ) (i : Fin t) (a : Bool) :
    toPort P k t ((transform P k).atCopy i (apex P k a)) = .inl a := rfl

@[simp] theorem toPort_inner (P : Template) (k t : ℕ) (i : Fin t) (e : P.E) (j : Fin k) :
    toPort P k t ((transform P k).atCopy i (inner P k e j)) = .inr (.inr ((i,e),j)) := rfl

@[simp] theorem toPort_slot (P : Template) (k t : ℕ) (i : Fin t) (e : P.E) (j : ℕ) :
    toPort P k t ((transform P k).atCopy i (slot P k e j)) = (P.power t).slot k (i,e) j := by
  cases j with
  | zero => exact toPort_old P k t i (P.src e)
  | succ j =>
    by_cases h : j < k
    · simp [slot, Shape.slot, h, Template.power]
      exact toPort_inner P k t i e ⟨j,h⟩
    · simp [slot, Shape.slot, h, Template.power]
      exact toPort_old P k t i (P.dst e)

private theorem adj_ordered {X W : Type} (G : SimpleGraph W) (f : X → W)
    (c : X → Bool) (p : X × X) (h : G.Adj (f p.1) (f p.2)) :
    G.Adj (f (ordered c p).1) (f (ordered c p).2) := by
  unfold ordered
  split
  · exact h.symm
  · exact h

end Transform

open Transform in
/-- Delete the extra links at old roots from the anchored graph. The remaining
edges give the transformed rooted power, with one global color flip. -/
theorem mount_transform_of_anchored (P : Template) (k t : ℕ) (ht : 0 < t) (hE : Nonempty P.E)
    {W : Type} (G : SimpleGraph W) (c : W → Bool) (hc : ∀ v w, G.Adj v w → c v ≠ c w)
    (ha : (P.power t).Anchored k G) : ((transform P k).power t).Mount G c := by
  obtain ⟨f,links,paths⟩ := ha
  have hE' : Nonempty (P.power t).E := hE.elim fun e => ⟨(⟨0,ht⟩,e)⟩
  refine ⟨(toPort P k t).toEmbedding.trans f, !(c (f (.inl false))), ?_, ?_⟩
  · intro v
    change c (f (toPort P k t v)) = _
    simpa only [color_toPort] using color_ports _ k hE' G c hc f links paths (toPort P k t v)
  · rintro ⟨i,d⟩
    apply adj_ordered G (fun v => f (toPort P k t ((transform P k).atCopy i v)))
      (color P k) (raw P k d)
    rcases d with ⟨e,j⟩ | u
    · simpa only [raw, toPort_slot] using paths (i,e) j.val (by omega)
    · simp only [raw, toPort_apex, toPort_old]
      exact links (.inr (i,u))

/-- An anchored upper bound for one powered shape suffices for the ordinary
colored upper of its transformed power, with the very same constant. -/
theorem transform_upper (P : Template) (k t : ℕ) {y : ℝ} (ht : 0 < t) (hE : Nonempty P.E)
    (h : (P.power t).AnchorUpper k y) : ((transform P k).power t).Upper y := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro W _ G c hc hm
  exact h W G fun ha => hm (mount_transform_of_anchored P k t ht hE G c hc ha)

end E571
