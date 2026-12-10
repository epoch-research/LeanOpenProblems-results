import Submission.API

/-! # Stars and the two-pole recursion on labeled shapes -/

namespace TuranReal

open SimpleGraph

namespace TwoPole

/-- A link to an old vertex, or a step along one old edge's thread. -/
abbrev Edge (F : Shape) (h : ℕ) := F.V ⊕ (F.E × Fin (h+1))

private def raw (F : Shape) (h : ℕ) : Edge F h → PoleV F h × PoleV F h
  | .inl v => (.inl (F.side v), .inr (.inl v))
  | .inr (e, i) => (thread F h e i.val, thread F h e (i.val+1))

/-- Both kinds of raw edges go up one level. The poles need not be at the same level. -/
private def level (F : Shape) (h : ℕ) : PoleV F h → ℕ
  | .inl false => 0
  | .inl true => h+1
  | .inr (.inl v) => if F.side v then h+2 else 1
  | .inr (.inr (_, i)) => i.val+2

private theorem level_thread (F : Shape) (h : ℕ) (e : F.E) (i : ℕ) (hi : i ≤ h+1) :
    level F h (thread F h e i) = i+1 := by
  cases i with
  | zero => simp [thread, level, F.src_side]
  | succ j =>
    by_cases hj : j < h
    · simp [thread, hj, level]
    · obtain rfl : j = h := by omega
      simp [thread, level, F.dst_side]

private theorem level_step (F : Shape) (h : ℕ) (l : Edge F h) :
    level F h (raw F h l).2 = level F h (raw F h l).1 + 1 := by
  rcases l with v | ⟨e,i⟩
  · cases hs : F.side v <;> simp [raw, level, hs]
  · have hi := i.isLt
    simp [raw, level_thread F h e _ (show i.val+1 ≤ h+1 by omega),
      level_thread F h e _ hi.le]

private def alt : ℕ → Bool
  | 0 => false
  | n+1 => !(alt n)

private def color (F : Shape) (h : ℕ) (v : PoleV F h) := alt (level F h v)

private def orient {X : Type} : Bool → X × X → X × X
  | false, p => p
  | true, p => p.swap

private def ends (F : Shape) (h : ℕ) (e : Edge F h) :=
  orient (color F h (raw F h e).1) (raw F h e)

private theorem end_colors (F : Shape) (h : ℕ) (e : Edge F h) :
    color F h (ends F h e).1 = false ∧ color F h (ends F h e).2 = true := by
  have hc : color F h (raw F h e).2 = !(color F h (raw F h e).1) := by
    unfold color
    rw [level_step]
    rfl
  cases hs : color F h (raw F h e).1 <;> simp [ends, hs, orient, hc]

/-- The full two-pole shape: replace each edge by its private thread and link
    both poles to every old vertex of their respective old side. -/
def shape (F : Shape) (h : ℕ) : Shape where
  V := PoleV F h
  E := Edge F h
  src e := (ends F h e).1
  dst e := (ends F h e).2
  side := color F h
  src_side e := (end_colors F h e).1
  dst_side e := (end_colors F h e).2

theorem nonempty_edges (F : Shape) (h : ℕ) (he : Nonempty F.E) : Nonempty (shape F h).E :=
  he.elim fun e => ⟨Sum.inl (F.src e)⟩

private theorem rel_orient {X : Type} {R : X → X → Prop} (sym : ∀ {u v}, R u v → R v u)
    (b : Bool) (p : X × X) : R (orient b p).1 (orient b p).2 ↔ R p.1 p.2 := by
  cases b
  · rfl
  · exact ⟨sym, sym⟩

/-- Routes already embed the full vertex set; reorienting the edges costs nothing. -/
theorem occurs_of_routes (F : Shape) (h : ℕ) {V : Type} (G : SimpleGraph V) :
    Routes F h G → Occurs (shape F h) G := by
  rintro ⟨f, hp, ht⟩
  refine ⟨f, fun e => (rel_orient (R := fun u v => G.Adj (f u) (f v))
    (fun a => a.symm) _ (raw F h e)).mpr ?_⟩
  rcases e with v | ⟨e,i⟩
  · exact hp v
  · exact ht e i.val (Nat.le_of_lt_succ i.isLt)

/-- The predicate travels from the false pole to every vertex: one complete
    thread suffices to connect the two pole neighborhoods. -/
private theorem propagate (F : Shape) (h : ℕ) (he : Nonempty F.E) (P : PoleV F h → Prop)
    (step : ∀ e, P (raw F h e).1 ↔ P (raw F h e).2) (v : PoleV F h) :
    P (.inl false) ↔ P v := by
  have pole (u : F.V) : P (.inl (F.side u)) ↔ P (.inr (.inl u)) := step (.inl u)
  have along (e : F.E) (i : ℕ) (hi : i ≤ h+1) :
      P (.inr (.inl (F.src e))) ↔ P (thread F h e i) := by
    induction i with
    | zero => simp [thread]
    | succ i ih => exact (ih (by omega)).trans (step (.inr (e, ⟨i, by omega⟩)))
  obtain ⟨e₀⟩ := he
  have start : P (.inl false) ↔ P (.inr (.inl (F.src e₀))) := by
    simpa only [F.src_side] using pole (F.src e₀)
  have finish : P (.inl true) ↔ P (.inr (.inl (F.dst e₀))) := by
    simpa only [F.dst_side] using pole (F.dst e₀)
  have complete : P (.inr (.inl (F.src e₀))) ↔ P (.inr (.inl (F.dst e₀))) := by
    simpa [thread] using along e₀ (h+1) le_rfl
  have poles (b : Bool) : P (.inl false) ↔ P (.inl b) := by
    cases b
    · rfl
    · exact (start.trans complete).trans finish.symm
  have old (u : F.V) : P (.inl false) ↔ P (.inr (.inl u)) := (poles _).trans (pole u)
  rcases v with b | (u | ⟨e,i⟩)
  · exact poles b
  · exact old u
  · simpa [thread, i.isLt] using (old (F.src e)).trans (along e (i.val+1) (by have := i.isLt; omega))

private theorem agree_iff {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    a = c ↔ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Coherence needs only one old edge, not coherence of the old diagram. -/
theorem coherent (F : Shape) (h : ℕ) (he : Nonempty F.E) : Coherent (shape F h) := by
  intro c good
  let P (x : PoleV F h) := c x = color F h x
  have step (e : Edge F h) : P (raw F h e).1 ↔ P (raw F h e).2 := by
    apply (rel_orient (R := fun u v => (P u ↔ P v)) (fun z => z.symm) _ _).mp
    exact agree_iff (good e) (by
      change color F h (ends F h e).1 ≠ color F h (ends F h e).2
      rw [(end_colors F h e).1, (end_colors F h e).2]
      decide)
  have all := propagate F h he P step
  by_cases h₀ : P (.inl false)
  · exact Or.inl fun v => (all v).mp h₀
  · right
    intro v
    have hv : c v ≠ color F h v := fun hv => h₀ ((all v).mpr hv)
    change c v = !(color F h v)
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ hv

/-- The key remembers old endpoint *pairs*, not just edge labels. This permits
    a flower in a shape which might have parallel labels elsewhere. -/
private def key (F : Shape) (h : ℕ) : Edge F h → F.V ⊕ ((F.V × F.V) × Fin (h+1))
  | .inl v => .inl v
  | .inr (e,i) => .inr ((F.src e, F.dst e), i)

private theorem unorient {X : Type} (L : X → ℕ) {p q : X × X} (hp : L p.1 < L p.2)
    (hq : L q.1 < L q.2) {b c : Bool} (he : orient b p = orient c q) : p = q := by
  rcases p with ⟨u,v⟩
  rcases q with ⟨x,y⟩
  cases b <;> cases c <;> simp_all [orient] <;> omega

private theorem thread_ne_pole (F : Shape) (h : ℕ) (e : F.E) (i : ℕ) (b : Bool) :
    thread F h e i ≠ .inl b := by
  unfold thread
  split_ifs <;> simp

private theorem recover_pair (F : Shape) (h : ℕ) (e d : F.E) (i : ℕ) (hi : i ≤ h)
    (hl : thread F h e i = thread F h d i)
    (hr : thread F h e (i+1) = thread F h d (i+1)) :
    (F.src e, F.dst e) = (F.src d, F.dst d) := by
  cases i with
  | zero =>
    cases h with
    | zero => simpa [thread] using And.intro hl hr
    | succ h =>
      obtain rfl : e = d := by simpa [thread] using hr
      rfl
  | succ j =>
    have hj : j < h := by omega
    obtain rfl : e = d := by simpa [thread, hj] using hl
    rfl

private theorem key_of_pair_eq (F : Shape) (h : ℕ) {x y : Edge F h}
    (he : ((shape F h).src x, (shape F h).dst x) = ((shape F h).src y, (shape F h).dst y)) :
    key F h x = key F h y := by
  have up (e : Edge F h) : level F h (raw F h e).1 < level F h (raw F h e).2 := by
    rw [level_step]; omega
  have eq := unorient (level F h) (up x) (up y) (show ends F h x = ends F h y from he)
  have hl := congrArg Prod.fst eq
  have hr := congrArg Prod.snd eq
  rcases x with v | ⟨e,i⟩ <;> rcases y with w | ⟨d,j⟩
  · simpa [raw, key] using hr
  · exact (thread_ne_pole F h d j _ hl.symm).elim
  · exact (thread_ne_pole F h e i _ hl).elim
  · have hi := i.isLt
    have hj := j.isLt
    have pos := congrArg (level F h) hl
    change level F h (thread F h e i.val) = level F h (thread F h d j.val) at pos
    rw [level_thread F h e _ hi.le, level_thread F h d _ hj.le] at pos
    obtain rfl : i = j := Fin.ext (by omega)
    exact congrArg (fun p : F.V × F.V => Sum.inr (p, i)) (recover_pair F h e d i.val (by omega) hl hr)

/-- In particular, the full construction preserves simplicity of an incidence diagram. -/
theorem simple (F : Shape) (h : ℕ) (hs : Function.Injective (fun e => (F.src e, F.dst e))) :
    Function.Injective (fun e => ((shape F h).src e, (shape F h).dst e)) := by
  intro x y hxy
  have hk := key_of_pair_eq F h hxy
  rcases x with v | ⟨e,i⟩ <;> rcases y with w | ⟨d,j⟩
  · exact congrArg Sum.inl (Sum.inl.inj hk)
  · cases hk
  · cases hk
  · have eq := Sum.inr.inj hk
    have ij : i = j := congrArg (fun p : (F.V × F.V) × Fin (h+1) => p.2) eq
    exact congrArg Sum.inr (Prod.ext (hs (congrArg Prod.fst eq)) ij)

section Flowers

variable {F : Shape} {r a b t : ℕ}

private abbrev PetalSlot (a b h : ℕ) := Fin a ⊕ (Fin h × Fin b)
private abbrev EdgeSlot (a b h : ℕ) := (Fin (h+1) × Fin b) ⊕ Fin a

private def root (P : Flower F r a b t) (h : ℕ) : Fin r ⊕ Bool → PoleV F h
  | .inl u => .inr (.inl (P.roots u))
  | .inr c => .inl c

private def petal (P : Flower F r a b t) (h : ℕ) : Fin t × PetalSlot a b h → PoleV F h
  | (i, .inl u) => .inr (.inl (P.petals (i,u)))
  | (i, .inr (j,d)) => .inr (.inr (P.edges (i,d), j))

private def edge (P : Flower F r a b t) (h : ℕ) : Fin t × EdgeSlot a b h → Edge F h
  | (i, .inl (j,d)) => .inr (P.edges (i,d), j)
  | (i, .inr u) => .inl (P.petals (i,u))

private theorem petal_inj (P : Flower F r a b t) (h : ℕ) : Function.Injective (petal P h) := by
  rintro ⟨i,s⟩ ⟨i',s'⟩ he
  rcases s with u | ⟨j,d⟩ <;> rcases s' with u' | ⟨j',d'⟩
  · have eq : (i,u) = (i',u') := P.petals.injective (Sum.inl.inj (Sum.inr.inj he))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  · cases he
  · cases he
  · have eq := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))
    have old : (i,d) = (i',d') := P.distinct (congrArg (fun e => (F.src e, F.dst e)) eq.1)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj old
    obtain rfl := eq.2
    rfl

private theorem edge_key_inj (P : Flower F r a b t) (h : ℕ) :
    Function.Injective (fun q => key F h (edge P h q)) := by
  rintro ⟨i,s⟩ ⟨i',s'⟩ he
  rcases s with ⟨j,d⟩ | u <;> rcases s' with ⟨j',d'⟩ | u'
  · have eq := Prod.mk.inj (Sum.inr.inj he)
    have old : (i,d) = (i',d') := P.distinct eq.1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj old
    obtain rfl := eq.2
    rfl
  · cases he
  · cases he
  · have eq : (i,u) = (i',u') := P.petals.injective (Sum.inl.inj he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl

/-- Membership in the roots or the indicated petal, before numbering the new slots. -/
private def Here (P : Flower F r a b t) (h : ℕ) (i : Fin t) (v : PoleV F h) :=
  (∃ u, v = root P h u) ∨ ∃ u, v = petal P h (i,u)

private theorem old_here (P : Flower F r a b t) (h : ℕ) (i : Fin t) {v : F.V}
    (hv : (∃ u, v = P.roots u) ∨ ∃ u, v = P.petals (i,u)) : Here P h i (.inr (.inl v)) := by
  rcases hv with ⟨u,rfl⟩ | ⟨u,rfl⟩
  · exact Or.inl ⟨.inl u, rfl⟩
  · exact Or.inr ⟨.inl u, rfl⟩

private theorem thread_here (P : Flower F r a b t) (h : ℕ) (i : Fin t) (d : Fin b) (j : ℕ) :
    Here P h i (thread F h (P.edges (i,d)) j) := by
  cases j with
  | zero => exact old_here P h i (P.local_src i d)
  | succ j =>
    by_cases hj : j < h
    · exact Or.inr ⟨.inr (⟨j,hj⟩, d), by simp [petal, thread, hj]⟩
    · simpa [thread, hj] using old_here P h i (P.local_dst i d)

private theorem ends_here (P : Flower F r a b t) (h : ℕ) (i : Fin t) (l : EdgeSlot a b h) :
    Here P h i ((shape F h).src (edge P h (i,l))) ∧ Here P h i ((shape F h).dst (edge P h (i,l))) := by
  apply (rel_orient (R := fun u v => Here P h i u ∧ Here P h i v) (fun z => ⟨z.2,z.1⟩) _ _).mpr
  rcases l with ⟨j,d⟩ | u
  · exact ⟨thread_here P h i d j.val, thread_here P h i d (j.val+1)⟩
  · exact ⟨Or.inl ⟨.inr (F.side (P.petals (i,u))), rfl⟩, Or.inr ⟨.inl u, rfl⟩⟩

/-- Lift the labeled flower. The only new vertices private to a petal are
    interiors of its chosen old edges; only old petal vertices use pole links. -/
def flower (P : Flower F r a b t) (h : ℕ) :
    Flower (shape F h) (r+2) (a+h*b) ((h+1)*b+a) t := by
  let R : Fin (r+2) ≃ Fin r ⊕ Bool :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finTwoEquiv)
  let A : Fin (a+h*b) ≃ PetalSlot a b h :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let B : Fin ((h+1)*b+a) ≃ EdgeSlot a b h :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  let pe := Equiv.prodCongr (Equiv.refl (Fin t)) A
  let ee := Equiv.prodCongr (Equiv.refl (Fin t)) B
  have translate (i : Fin t) (v : PoleV F h) (hv : Here P h i v) :
      (∃ u, v = root P h (R u)) ∨ ∃ u, v = petal P h (i, A u) := by
    rcases hv with ⟨u,hu⟩ | ⟨u,hu⟩
    · exact Or.inl ⟨R.symm u, by simpa only [Equiv.apply_symm_apply] using hu⟩
    · exact Or.inr ⟨A.symm u, by simpa only [Equiv.apply_symm_apply] using hu⟩
  exact {
    roots := fun u => root P h (R u)
    petals := ⟨fun q => petal P h (pe q), (petal_inj P h).comp pe.injective⟩
    edges := fun q => edge P h (ee q)
    distinct := by
      intro x y eq
      exact ee.injective (edge_key_inj P h (key_of_pair_eq F h eq))
    local_src := fun i e => translate i _ (ends_here P h i (B e)).1
    local_dst := fun i e => translate i _ (ends_here P h i (B e)).2 }

end Flowers
end TwoPole

/-- The recursive shape step, including containment in every host supplying routes. -/
theorem step_shapes (F : Shape) {r a b t : ℕ} (he : Nonempty F.E) (_hc : Coherent F)
    (P : Flower F r a b t) (h : ℕ) :
    ∃ F' : Shape, Nonempty F'.E ∧ Coherent F' ∧
      Nonempty (Flower F' (r+2) (a+h*b) ((h+1)*b+a) t) ∧
      ∀ (V : Type) (G : SimpleGraph V), Routes F h G → Occurs F' G :=
  ⟨TwoPole.shape F h, TwoPole.nonempty_edges F h he, TwoPole.coherent F h he,
    ⟨TwoPole.flower P h⟩, fun _ G => TwoPole.occurs_of_routes F h G⟩

namespace Star

/-- The center is `none`; the leaves and the edges are both indexed by `Fin t`. -/
def shape (t : ℕ) : Shape where
  V := Option (Fin t)
  E := Fin t
  src _ := none
  dst := some
  side := Option.isSome
  src_side _ := rfl
  dst_side _ := rfl

theorem nonempty_edges (t : ℕ) (ht : 0 < t) : Nonempty (shape t).E := ⟨⟨0, ht⟩⟩

theorem simple (t : ℕ) : Function.Injective (fun e => ((shape t).src e, (shape t).dst e)) := by
  intro x y he
  exact Option.some.inj (congrArg Prod.snd he)

theorem coherent (t : ℕ) : Coherent (shape t) := by
  intro c good
  have leaf (i : Fin t) : c (some i) = !(c none) :=
    (show ∀ a b : Bool, a ≠ b → b = !a by decide) _ _ (good i)
  cases hc : c none
  · left
    rintro (_ | i)
    · exact hc
    · change c (some i) = true
      simpa only [hc, Bool.not_false] using leaf i
  · right
    rintro (_ | i)
    · exact hc
    · change c (some i) = false
      simpa only [hc, Bool.not_true] using leaf i

def flower (t : ℕ) : Flower (shape t) 1 1 1 t where
  roots _ := none
  petals := ⟨fun p => some p.1, by
    intro x y he
    exact Prod.ext (Option.some.inj he) (Subsingleton.elim _ _)⟩
  edges := Prod.fst
  distinct := by
    intro x y he
    exact Prod.ext (simple t he) (Subsingleton.elim _ _)
  local_src _ _ := Or.inl ⟨0,rfl⟩
  local_dst _ _ := Or.inr ⟨0,rfl⟩

/-- A host with more than `t * |V|` edges has a vertex with at least `t`
    neighbors, giving an embedding even when there are edges among the leaves. -/
theorem upper (t : ℕ) (ht : 0 < t) : Upper (shape t) 0 := by
  classical
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro V _ G _ dense
  have hd : t * Fintype.card V < G.edgeFinset.card := by
    have h : (t : ℝ) * Fintype.card V < G.edgeFinset.card := by simpa using dense
    exact_mod_cast h
  obtain ⟨v,hv⟩ : ∃ v, t ≤ G.degree v := by
    by_contra! small
    have bound : ∑ v, G.degree v ≤ ∑ _ : V, t := Finset.sum_le_sum (fun v _ => (small v).le)
    have ub : 2 * G.edgeFinset.card ≤ t * Fintype.card V := by
      simpa [G.sum_degrees_eq_twice_card_edges, Nat.mul_comm] using bound
    omega
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hv
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let put : Option (Fin t) → V := fun x => x.elim v (fun i => (f i).val)
  have adj (i : Fin t) : G.Adj v (f i).val := (f i).property
  have inj : Function.Injective put := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact ((adj j).ne he).elim
    · exact ((adj i).ne he.symm).elim
    · exact congrArg some (f.injective (Subtype.ext he))
  exact ⟨⟨put, inj⟩, adj⟩

end Star

/-- The base of the recursion, with one center root and one leaf in each petal. -/
theorem star_shapes (t : ℕ) (ht : 0 < t) :
    ∃ F : Shape, Nonempty F.E ∧ Coherent F ∧ Nonempty (Flower F 1 1 1 t) ∧ Upper F 0 :=
  ⟨Star.shape t, Star.nonempty_edges t ht, Star.coherent t, ⟨Star.flower t⟩, Star.upper t ht⟩

end TuranReal
