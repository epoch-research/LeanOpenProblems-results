import FormalConjecturesUtil

/-!
A turn cost on consecutive elements of a cyclic word. A cut at a repeated vertex swaps precisely
one pair of successors, and increases total cost by at most one when the cost is a weak descent.
-/
namespace CirclePack

variable {α : Type*}

/-- Open edge transition weight of the nonempty list `x :: l`. -/
def openc (c : α → α → ℕ) (x : α) : List α → ℕ
  | [] => 0
  | a :: l => c x a + openc c a l

/-- Cyclic edge transition weight, closing back to the first edge. -/
def cyc (c : α → α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => openc c a l + c (l.getLastD a) a

@[simp] theorem openc_append (c : α → α → ℕ) (x y : α) (l m : List α) :
    openc c x (l ++ y :: m) = openc c x l + c (l.getLastD x) y + openc c y m := by
  induction l generalizing x with
  | nil => simp [openc]
  | cons a l ih => simp [openc, ih, Nat.add_assoc, List.getLast?_cons]

theorem cyc_append (c : α → α → ℕ) (x y : α) (l m : List α) :
    cyc c ((x :: l) ++ (y :: m)) = openc c x l + c (l.getLastD x) y +
       openc c y m + c (m.getLastD y) x := by
  simp [cyc, List.getLast?_cons]

theorem cyc_append_comm (c : α → α → ℕ) (l m : List α) :
    cyc c (l ++ m) = cyc c (m ++ l) := by
  cases l with
  | nil => simp
  | cons x l =>
    cases m with
    | nil => simp
    | cons y m => rw [cyc_append,cyc_append]; omega

/-- The cost of turning from `e` to `f`: the opposite endpoint does not strictly advance. -/
def bad {β : Type*} [LinearOrder β] (s t : α → β) (e f : α) : ℕ :=
  if t f ≤ s e then 1 else 0

/-- Swapping two successors can increase the number of descents of their transports by at most one. -/
theorem bad_swap {β : Type*} [LinearOrder β] (s t : α → β) (a b x y : α) :
    bad s t a x + bad s t b y ≤ bad s t a y + bad s t b x + 1 := by
  unfold bad
  split_ifs <;> first | decide | omega | (expose_names; order)

theorem cyc_bad_split {β : Type*} [LinearOrder β] (s t : α → β) (l m : List α) :
    cyc (bad s t) l + cyc (bad s t) m ≤ cyc (bad s t) (l ++ m) + 1 := by
  cases l with
  | nil => simp [cyc]
  | cons x l =>
    cases m with
    | nil => simp [cyc]
    | cons y m =>
      rw [cyc_append]
      simp only [cyc]
      have := bad_swap s t (l.getLastD x) (m.getLastD y) x y
      omega

/-- A breakpoint of a walk. -/
noncomputable def gap {V : Type*} (src dst : α → V) (a b : α) : ℕ :=
  open scoped Classical in if dst a = src b then 0 else 1

/-- Two occurrences of the same starting vertex furnish a two-piece cut, after a rotation. -/
theorem dup_split {V : Type*} (src : α → V) (l : List α) (h : ¬ (l.map src).Nodup) :
    ∃ (a b : α) (pre gap post : List α),
       l = pre ++ a :: (gap ++ b :: post) ∧ src a = src b := by
  classical
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : src x ∈ xs.map src
    · obtain ⟨b,hb,heq⟩ := List.mem_map.mp hx
      obtain ⟨p,q,h',_⟩ := List.eq_append_cons_of_mem hb
      exact ⟨x,b,[],p,q,by simp [h'],heq.symm⟩
    · simp [hx] at h
      obtain ⟨a,b,p,g,q,rfl,h'⟩ := ih h
      exact ⟨a,b,x::p,g,q,rfl,h'⟩

/-- Given a closed chain of directed edges, cut it into vertex-simple closed chains. At the same
time track every turn-cost for which successor swapping increases total cost by at most one. -/
theorem split_chains {ι V : Type*} (src dst : α → V) (c : ι → α → α → ℕ)
    (hc : ∀ i a b x y, src x = src y →
      c i a x + c i b y ≤ c i a y + c i b x + 1)
    (l : List α) (hne : l ≠ []) (hl : cyc (gap src dst) l = 0) :
    ∃ d : List (List α), d.flatten.Perm l ∧
     (∀ z ∈ d, z ≠ [] ∧ cyc (gap src dst) z = 0 ∧ (z.map src).Nodup) ∧
     ∀ i, (d.map (cyc (c i))).sum + 1 ≤ cyc (c i) l + d.length := by
  classical
  by_cases h : (l.map src).Nodup
  · exact ⟨[l],by simp,by simpa using ⟨hne,hl,h⟩, by simp⟩
  obtain ⟨x,y,p,g,q,rfl,heq⟩ := dup_split _ _ h
  let l₁ := x::g
  let l₂ := y::(q ++ p)
  have hrot (f : α → α → ℕ) :
      cyc f (p ++ x :: (g ++ y :: q)) = cyc f (l₁ ++ l₂) := by
    rw [cyc_append_comm f p]; simp [l₁,l₂]
  rw [hrot,cyc_append] at hl
  have eqp (z : α) : gap src dst z x = gap src dst z y := by simp [gap,heq]
  have h₁ : cyc (gap src dst) l₁ = 0 := by
    simp only [l₁,cyc,eqp]; omega
  have h₂ : cyc (gap src dst) l₂ = 0 := by
    simp only [l₂,cyc,←eqp]; omega
  obtain ⟨d₁,hd₁,hz₁,hw₁⟩ := split_chains src dst c hc l₁ (by simp [l₁]) h₁
  obtain ⟨d₂,hd₂,hz₂,hw₂⟩ := split_chains src dst c hc l₂ (by simp [l₂]) h₂
  refine ⟨d₁++d₂,?_,?_,?_⟩
  · rw [List.flatten_append]
    apply (hd₁.append hd₂).trans
    simpa [l₁,l₂] using (List.perm_append_comm (l₁ := x :: (g ++ y :: q)) (l₂ := p))
  · simp only [List.mem_append]; intro z hz; exact hz.elim (hz₁ z) (hz₂ z)
  · intro i
    have hswap := hc i (g.getLastD x) ((q++p).getLastD y) x y heq
    specialize hw₁ i; specialize hw₂ i
    simp only [l₁,l₂,cyc] at hw₁ hw₂
    rw [hrot,cyc_append]
    simp only [List.map_append,List.sum_append,List.length_append]
    omega
termination_by l.length
decreasing_by all_goals (simp_all [l₁, l₂]; omega)

/-- The list of transitions, including the closing transition. -/
def turns (l : List α) : List (α × α) := l.zip (l.rotate 1)

@[simp] theorem fst_turns (l : List α) : (turns l).map Prod.fst = l :=
  List.map_fst_zip (by simp)

@[simp] theorem snd_turns (l : List α) : (turns l).map Prod.snd = l.rotate 1 :=
  List.map_snd_zip (by simp)

theorem zip_close (c : α → α → ℕ) (l : List α) (x y : α) :
    (((x::l).zip (l++[y])).map (Function.uncurry c)).sum = openc c x l + c (l.getLastD x) y := by
  induction l generalizing x with
  | nil => simp [openc,Function.uncurry]
  | cons z l ih => simp [openc,Function.uncurry, ih, Nat.add_assoc,List.getLast?_cons]

theorem cyc_eq_turns (c : α → α → ℕ) (l : List α) :
    cyc c l = ((turns l).map (Function.uncurry c)).sum := by
  cases l with
  | nil => simp [cyc,turns]
  | cons a l => simpa [cyc,turns] using (zip_close c l a a).symm

theorem cyc_eq_zero_iff (c : α → α → ℕ) (l : List α) :
    cyc c l = 0 ↔ ∀ a b, (a,b) ∈ turns l → c a b = 0 := by
  rw [cyc_eq_turns, List.sum_eq_zero_iff]
  simp [Function.uncurry]; grind

theorem first_mem_turns (l : List α) {e : α} :
    e ∈ l ↔ ∃ f, (e,f) ∈ turns l := by
  conv_lhs => rw [← fst_turns l, List.mem_map]
  constructor
  · rintro ⟨⟨e,f⟩,h,rfl⟩; exact ⟨f,h⟩
  · rintro ⟨f,h⟩; exact ⟨(e,f),h,rfl⟩

theorem last_mem_turns (l : List α) {f : α} :
    f ∈ l ↔ ∃ e, (e,f) ∈ turns l := by
  conv_lhs => rw [← List.mem_rotate (n := 1), ← snd_turns l,List.mem_map]
  constructor
  · rintro ⟨⟨e,f⟩,h,rfl⟩; exact ⟨e,h⟩
  · rintro ⟨e,h⟩; exact ⟨(e,f),h,rfl⟩

/-- In a nonempty closed trail on a two-coloured graph, there is a descent on each of the vertex
parts. Choose the vertex of minimum rank on that side, and consider the two-step arriving there. -/
theorem exists_bad_at {V β : Type*} [LinearOrder β] (r : V → β) (src dst : α → V) (col : V → Bool)
    (l : List α) (N : l ≠ []) (hc : cyc (gap src dst) l = 0)
    (hb : ∀ e ∈ l, col (src e) ≠ col (dst e)) (b : Bool) :
    ∃ e f, (e,f) ∈ turns l ∧ col (dst f) = b ∧ bad (r ∘ src) (r ∘ dst) e f = 1 := by
  classical
  have C (e f : α) (H : (e,f) ∈ turns l) : dst e = src f := by
    simpa [gap] using (cyc_eq_zero_iff _ _).mp hc e f H
  have hd : ∃ f ∈ l, col (dst f) = b := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil l N
    by_cases he' : col (dst e) = b
    · exact ⟨_,he,he'⟩
    obtain ⟨f,h⟩ := (first_mem_turns _).mp he
    have hf := (last_mem_turns _).mpr ⟨_,h⟩
    exact ⟨_,hf,by have := hb f hf; rw [← C e f h] at this; cases b <;> grind⟩
  let L := l.toFinset.filter (fun e => col (dst e) = b)
  have hL : L.Nonempty := by simpa [L,Finset.Nonempty] using hd
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image L (fun e => r (dst e)) hL
  have hf' : f ∈ l ∧ col (dst f) = b := by simpa [L] using hf
  obtain ⟨e,hef⟩ := (last_mem_turns _).mp hf'.1
  have he := (first_mem_turns _).mpr ⟨f,hef⟩
  obtain ⟨d,hde⟩ := (last_mem_turns _).mp he
  have hd := (first_mem_turns _).mpr ⟨e,hde⟩
  have hcol : col (dst d) = b := by
    rw [C _ _ hde]; have h₁ := hb e he; have h₂ := hb f hf'.1
    rw [C _ _ hef] at h₁; rw [hf'.2] at h₂; cases b <;> grind
  have hle := hmin d (by simpa [L] using And.intro hd hcol)
  rw [C _ _ hde] at hle
  exact ⟨_,_,hef,hf'.2, by simp [bad,hle]⟩

/-- Every nonempty closed chain in a bipartite graph has two or more descents. -/
theorem bip_two {V β : Type*} [LinearOrder β] (r : V → β) (src dst : α → V) (col : V → Bool)
    (l : List α) (N : l ≠ []) (hc : cyc (gap src dst) l = 0)
    (hb : ∀ e ∈ l, col (src e) ≠ col (dst e)) :
    2 ≤ cyc (bad (r ∘ src) (r ∘ dst)) l := by
  classical
  obtain ⟨e₀,f₀,h₀,c₀,b₀⟩ := exists_bad_at r src dst col l N hc hb false
  obtain ⟨e₁,f₁,h₁,c₁,b₁⟩ := exists_bad_at r src dst col l N hc hb true
  let F := Function.uncurry (bad (r ∘ src) (r ∘ dst))
  suffices H : F (e₀,f₀) + F (e₁,f₁) ≤ ((turns l).map F).sum by simpa [F,b₀,b₁,cyc_eq_turns] using H
  have hne : (e₀,f₀) ≠ (e₁,f₁) := by grind
  obtain ⟨p,q,h',_⟩ := List.eq_append_cons_of_mem h₀
  rw [h'] at h₁ ⊢
  have h₁' : (e₁,f₁) ∈ p ++ q := by simpa [hne.symm] using h₁
  have hbound := List.single_le_sum (l := (p++q).map F) (fun n _ => Nat.zero_le n) _ (List.mem_map_of_mem (f := F) h₁')
  simp [List.sum_append] at hbound ⊢; omega

/-- Two fixed-point-free involutions on a finite dart set can be simultaneously two-coloured,
with endpoints of every pair opposite.  Equivalently their union consists of alternating even
cycles (allowing a double edge). -/
theorem color_two_matchings [Finite α] (p s : Equiv.Perm α)
    (hp : Function.Involutive p) (hs : Function.Involutive s)
    (hpn : ∀ x, p x ≠ x) (hsn : ∀ x, s x ≠ x) :
    ∃ c : α → Bool, (∀ x, c (s x) ≠ c x) ∧ (∀ x, c (p x) ≠ c x) := by
  classical
  let t := p * s
  have stop (n : ℕ) : ∀ x, (t^n) x ≠ s x := by
    induction n using Nat.twoStepInduction with
    | zero => exact fun x => (hsn x).symm
    | one => simpa [t] using fun x => hpn (s x)
    | more n ih _ =>
      intro x hx
      apply ih (t x)
      have heq : t ((t^n) (t x)) = s x := by
        rwa [show t ((t^n) (t x)) = (t^(n+2)) x by rw [pow_succ',pow_succ]; rfl]
      apply t.injective
      rw [heq]; simp [t,hs _,hp _]
  let q := Equiv.Perm.SameCycle.setoid t
  let Q := Quotient q
  let := Fintype.ofFinite Q
  let idx (x : α) := ((Fintype.equivFin Q) (Quotient.mk q x)).val
  have dis (x : α) : idx x ≠ idx (s x) := by
    intro h
    have hQ := (Fintype.equivFin Q).injective (Fin.ext h)
    obtain ⟨n,hn⟩ := (show t.SameCycle x (s x) from Quotient.exact hQ).exists_nat_pow_eq
    exact stop n x hn
  have ht (x : α) : idx (t x) = idx x := by
    have h : t.SameCycle (t x) x := Equiv.Perm.SameCycle.rfl.apply_left
    exact congrArg (fun z : Q => ((Fintype.equivFin Q) z).val) (Quotient.sound h)
  refine ⟨fun x => decide (idx x < idx (s x)), ?_, ?_⟩
  · intro x; dsimp only; rw [hs]; specialize dis x; grind
  · intro x
    have h₁ : idx (p x) = idx (s x) := by simpa [t,hs _] using ht (s x)
    have h₂ : idx x = idx (s (p x)) := by simpa [t,hs _,hp _] using ht (s (p x))
    dsimp only; rw [h₁,←h₂]; specialize dis x; grind

/-- Select one dart in each pair and across each unoriented edge.  `step j` is the local pair
containing the incoming copy of the selected outgoing dart in pair `j`. -/
theorem paired_ports {J : Type*} [Finite J] (s : Equiv.Perm (J × Bool))
    (hs : Function.Involutive s) (hsn : ∀ x, s x ≠ x) :
    ∃ (w : J → Bool) (step : Equiv.Perm J),
      ∀ j, s (j,w j) = (step j, !(w (step j))) := by
  classical
  let p : Equiv.Perm (J × Bool) :=
    { toFun := fun z => (z.1,!z.2), invFun := fun z => (z.1,!z.2)
      left_inv := by rintro ⟨j, b⟩; simp
      right_inv := by rintro ⟨j, b⟩; simp }
  have hp : Function.Involutive p := by rintro ⟨j,b⟩; simp [p]
  have hpn (x : J × Bool) : p x ≠ x := by rcases x with ⟨j,b⟩; simp [p]
  obtain ⟨c,hcs,hcp⟩ := color_two_matchings p s hp hs hpn hsn
  let w (j : J) := c (j,true)
  have hdir (j : J) (b : Bool) : c (j,b) = decide (b = w j) := by
    have h := hcp (j,true)
    cases b <;> cases he : c (j,true) <;> cases he' : c (j,false) <;> simp [w,p,he,he'] at *
  let f (j : J) := (s (j,w j)).1
  let g (j : J) := (s (j,!(w j))).1
  have hf (j : J) : s (j,w j) = (f j,!(w (f j))) := by
    apply Prod.ext
    · rfl
    have h := hcs (j,w j)
    change c (f j, (s (j,w j)).2) ≠ c (j,w j) at h
    rw [hdir,hdir] at h
    dsimp only; cases e : (s (j,w j)).2 <;> cases f' : w (f j) <;> simp_all
  have hg (j : J) : s (j,!(w j)) = (g j,w (g j)) := by
    apply Prod.ext
    · rfl
    have h := hcs (j,!(w j))
    change c (g j, (s (j,!(w j))).2) ≠ c (j,!(w j)) at h
    rw [hdir,hdir] at h
    simpa using h
  exact ⟨w,⟨f,g,fun j => congrArg Prod.fst (show s (f j,!(w (f j))) = _ by rw [←hf,hs]),
      fun j => congrArg Prod.fst (show s (g j,w (g j)) = _ by rw [←hg,hs])⟩,hf⟩

open SimpleGraph

open scoped Classical in
/-- Parametrization of the sorted half-edges by consecutive pairs at each vertex. -/
lemma even_ports {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) :
    ∃ (k : V → ℕ) (port : ((Σ v, Fin (k v)) × Bool) ≃ G.Dart),
      (∀ (v : V) (i : Fin (k v)) (b : Bool), (port (⟨v,i⟩,b)).fst = v) ∧
      ∀ v (i j : Fin (k v)), i < j → ∀ b c : Bool,
       (port (⟨v,i⟩,b)).snd < (port (⟨v,j⟩,c)).snd := by
  classical
  choose k hk using he
  have h (v : V) : (G.neighborFinset v).card = k v * 2 := by simpa [mul_two] using hk v
  let tag (v : V) : (Fin (k v) × Bool) ≃ (G.neighborFinset v) :=
    ((Equiv.prodCongr (.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
      ((G.neighborFinset v).orderIsoOfFin (h v)).toEquiv
  let dart : (Σ v : V, (G.neighborFinset v : Type _)) ≃ G.Dart :=
    { toFun := fun ⟨v,z⟩ => ⟨(v,z.1), (G.mem_neighborFinset _ _).1 z.2⟩
      invFun := fun d => ⟨d.fst,⟨d.snd,(G.mem_neighborFinset _ _).2 d.adj⟩⟩
      left_inv := by rintro ⟨v,z⟩; rfl
      right_inv := by intro d; rfl }
  let port := ((Equiv.sigmaProdDistrib (fun v => Fin (k v)) Bool).trans
    (Equiv.sigmaCongrRight tag)).trans dart
  refine ⟨k,port,fun v i b => rfl, ?_⟩
  intro v i j hij b c
  change ((tag v (i,b)).val) < ((tag v (j,c)).val)
  apply ((G.neighborFinset v).orderEmbOfFin (h v)).strictMono
  change (finTwoEquiv.symm b).val + 2 * i.val < (finTwoEquiv.symm c).val + 2 * j.val
  have hb := (finTwoEquiv.symm b).isLt
  omega

/-- In each finite cycle of pair-indices there is only one wrap from the last to first. -/
lemma finRotate_lt_or_last {k : ℕ} (j : Fin k) : j < finRotate k j ∨ j.val + 1 = k := by
  cases k with
  | zero => exact j.elim0
  | succ k => by_cases h : j = Fin.last k
              · simp [h]
              · exact Or.inl ((lt_finRotate_iff_ne_last _).2 h)

open scoped Classical in
/-- A transition system covering each edge once, with at most one successor descent per vertex. -/
lemma sorted_system {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) :
    ∃ (k : V → ℕ) (d : (Σ v, Fin (k v)) → G.Dart) (Q : Equiv.Perm (Σ v, Fin (k v))),
      Function.Injective (fun j => (d j).edge) ∧ (∀ e ∈ G.edgeSet, ∃ j, (d j).edge = e) ∧
      (∀ j, (d j).snd = (d (Q j)).fst) ∧
      (∑ j, bad (fun i => (d i).fst) (fun i => (d i).snd) j (Q j)) ≤ Fintype.card V := by
  classical
  obtain ⟨k,p,hp₁,hp₂⟩ := even_ports G he
  let J := Σ v, Fin (k v)
  let s : Equiv.Perm (J × Bool) := p.trans
    ((Dart.symm_involutive.toPerm Dart.symm).trans p.symm)
  have hs (z : J × Bool) : p (s z) = (p z).symm := p.apply_symm_apply _
  obtain ⟨w,step,h⟩ := paired_ports s (fun z => p.injective (by simp [hs]))
    (fun z h' => (p z).symm_ne (by simpa [h'] using (hs z).symm))
  let shift : Equiv.Perm J := Equiv.sigmaCongrRight (fun v => finRotate (k v))
  let Q := step.trans shift
  let d (j : J) := p (j, w j)
  have hl (i : J) : (p (step i,!(w (step i)))) = (d i).symm := by rw [← h]; exact hs _
  have hd (i : J) : (d i).fst = i.1 := hp₁ _ _ _
  have ht (i : J) : (d i).snd = (step i).1 := by
    have hg := congrArg (fun e : G.Dart => e.fst) (hl i)
    rw [hp₁] at hg; exact hg.symm
  refine ⟨k,d,Q,?_,?_,?_,?_⟩
  · intro i j hij
    obtain eq | eq := (SimpleGraph.dart_edge_eq_iff _ _).mp hij
    · exact congrArg Prod.fst (p.injective eq)
    · rw [←hl] at eq
      have he := p.injective eq
      have hfst : i = step j := congrArg Prod.fst he
      have hsnd : w i = !(w (step j)) := congrArg Prod.snd he
      simp [hfst] at hsnd
  · intro e he
    obtain ⟨z,hze⟩ : ∃ z : G.Dart, z.edge = e := by
      induction e using Sym2.ind with
      | _ x y => exact ⟨⟨(x,y),he⟩,rfl⟩
    obtain ⟨⟨j,b⟩,rfl⟩ := p.surjective z
    by_cases hb : b = w j
    · exact ⟨j,by simpa [d,←hb] using hze⟩
    · have hb' : b = !(w j) := by cases b <;> cases h' : w j <;> simp_all
      obtain ⟨i,rfl⟩ := step.surjective j
      rw [hb',hl,Dart.edge_symm] at hze
      exact ⟨i,hze⟩
  · exact fun i => (ht i).trans (hd (Q i)).symm
  · have hbad (i : J) : (d (Q i)).snd ≤ (d i).fst → (step i).2.val + 1 = k (step i).1 := by
      intro hi
      obtain hlt | hlast := finRotate_lt_or_last (step i).2
      · exfalso; apply (not_lt_of_ge hi)
        have hsnd := congrArg (fun e : G.Dart => e.snd) (hl i)
        change (p (step i, !(w (step i)))).snd = (d i).fst at hsnd
        rw [←hsnd]
        exact hp₂ _ _ _ hlt _ _
      · exact hlast
    rw [show (∑ j, bad (fun i => (d i).fst) (fun i => (d i).snd) j (Q j)) =
        (Finset.univ.filter fun i => (d (Q i)).snd ≤ (d i).fst).card from Finset.sum_boole ..]
    apply Finset.card_le_card_of_injOn (fun i : J => (step i).1) (t := Finset.univ) ?_ ?_
    · simp [Set.MapsTo]
    · intro i hi j hj hEq; apply step.injective
      have hi' := hbad i (Finset.mem_filter.mp hi).2
      have hj' := hbad j (Finset.mem_filter.mp hj).2
      rcases hsi : step i with ⟨vi,ii⟩
      rcases hsj : step j with ⟨vj,ij⟩
      dsimp only at hEq; rw [hsi,hsj] at hEq
      dsimp only at hEq; subst vj
      rw [hsi] at hi'; rw [hsj] at hj'
      have eq' : ii = ij := Fin.ext (by simpa [hi',hj'] using
        (show ii.val = ij.val by dsimp at hi' hj'; omega))
      rw [eq']

/-- Read all orbits of a fixed-point-free permutation as closed lists, partitioning its domain. -/
theorem perm_chains [Fintype α] (p : Equiv.Perm α) (hp : ∀ x, p x ≠ x) :
    ∃ L : List (List α), L.flatten.Nodup ∧ (∀ a : α, a ∈ L.flatten) ∧
    ∀ l ∈ L, l ≠ [] ∧ turns l = l.map (fun x => (x,p x)) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let := Fintype.ofFinite Q
  let orb := fun q : Q => p.toList q.out
  have mem (q : Q) (x : α) : x ∈ orb q ↔ q = Quotient.mk _ x := by
    rw [Equiv.Perm.mem_toList_iff]
    exact ⟨fun he => Quotient.eq_mk_iff_out.2 he.1, fun h =>
      ⟨Quotient.eq_mk_iff_out.1 h, Equiv.Perm.mem_support.mpr (hp _)⟩⟩
  let L := (Finset.univ : Finset Q).toList.map orb
  refine ⟨L,?_,?_,?_⟩
  · rw [List.nodup_flatten]; refine ⟨?_,?_⟩
    · intro l hl; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl; exact p.nodup_toList _
    · rw [show L = _ from rfl,List.pairwise_map]; apply (Finset.nodup_toList _).imp_of_mem
      intro q₁ q₂ _ _ hq x h₁ h₂

      exact hq ((mem _ _ |>.mp h₁).trans ((mem _ _ |>.mp h₂).symm))
  · intro x; apply List.mem_flatten.mpr; exact ⟨orb (Quotient.mk _ x),by simp [L],(mem _ _).2 rfl⟩
  · intro l hl; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    refine ⟨by simp [orb,hp], ?_⟩
    have hR : (orb q).rotate 1 = (orb q).map p := by
      rw [← List.pmap_next_eq_rotate_one _ (p.nodup_toList _)]
      exact (List.pmap_congr_left (orb q) (g := fun a (_ : True) => p a) (H₂ := fun _ _ => trivial)
        (fun a ha _ _ => p.next_toList_eq_apply _ a ha)).trans (List.pmap_eq_map _)
    rw [turns,hR,List.map_prod_left_eq_zip]

theorem split_all {V : Type*} (src dst : α → V) (c : α → α → ℕ)
    (hc : ∀ a b x y, src x = src y →
      c a x + c b y ≤ c a y + c b x + 1)
    (L : List (List α)) (hL : ∀ l ∈ L, l ≠ [] ∧ cyc (gap src dst) l = 0) :
    ∃ D : List (List α), D.flatten.Perm L.flatten ∧
     (∀ z ∈ D, z ≠ [] ∧ cyc (gap src dst) z = 0 ∧ (z.map src).Nodup) ∧
     (D.map (cyc c)).sum ≤ (L.map (cyc c)).sum + D.length := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons l L ih =>
    obtain ⟨d₁,hd₁,hz₁,hw₁⟩ := split_chains (ι := Unit) src dst (fun _ => c)
      (fun _ => hc) l (hL _ (by simp)).1 (hL _ (by simp)).2
    obtain ⟨d₂,hd₂,hz₂,hw₂⟩ := ih (fun l hl => hL l (by simp [hl]))
    refine ⟨d₁++d₂,by simpa using hd₁.append hd₂, ?_, ?_⟩
    · intro z hz; exact (List.mem_append.mp hz).elim (hz₁ z) (hz₂ z)
    · have h := hw₁ (); simp at h
      simp only [List.map_append,List.sum_append,List.length_append,List.map_cons,List.sum_cons]
      omega

lemma openc_map {β : Type*} (c : β → β → ℕ) (d : α → β) (e : α) (l : List α) :
    openc c (d e) (l.map d) = openc (fun x y => c (d x) (d y)) e l := by
  induction l generalizing e <;> simp [openc, *]

lemma cyc_map {β : Type*} (c : β → β → ℕ) (d : α → β) (l : List α) :
    cyc c (l.map d) = cyc (fun x y => c (d x) (d y)) l := by
  cases l with
  | nil => simp [cyc]
  | cons e l => simp [cyc, openc_map, List.getLast?_map, Option.getD_map]

open scoped Classical in
/-- Even-degree graphs have decompositions into simple directed cyclic dart words for which the
sum of two-step descents, minus the number of cycles, is at most the number of graph vertices. -/
theorem even_certificate {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) :
    ∃ D : List (List G.Dart), (D.flatten.map Dart.edge).Nodup ∧
    (∀ e ∈ G.edgeSet, e ∈ D.flatten.map Dart.edge) ∧
    (∀ l ∈ D, l ≠ [] ∧ cyc (gap (·.fst) (·.snd)) l = 0 ∧ (l.map (·.fst)).Nodup) ∧
    (D.map (cyc (bad (·.fst) (·.snd)))).sum ≤ Fintype.card V + D.length := by
  classical
  obtain ⟨k,d,Q,hinj,hcover,hte,hcost⟩ := sorted_system G he
  let J := Σ v, Fin (k v)
  let s (j : J) := (d j).fst
  let t (j : J) := (d j).snd
  let c := bad s t
  have hnf (j : J) : Q j ≠ j := fun hj => (d j).snd_ne_fst (by simpa [hj] using hte j)
  obtain ⟨L,hn,hm,hL⟩ := perm_chains Q hnf
  have Hzero (l : List J) (hl : l ∈ L) : cyc (gap s t) l = 0 := by
    rw [cyc_eq_turns,(hL _ hl).2]
    simp [s,t,gap,hte,Function.uncurry,Function.comp_def]
  obtain ⟨D,hd,hz,hw⟩ := split_all s t c (fun a b x y _ => bad_swap ..) L (fun _ hl => ⟨(hL _ hl).1, Hzero _ hl⟩)
  refine ⟨D.map (List.map d), ?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, List.map_map]
    exact (hd.nodup_iff.mpr hn).map hinj
  · intro e he
    obtain ⟨j,rfl⟩ := hcover _ he
    rw [← List.map_flatten,List.map_map]
    exact List.mem_map_of_mem (hd.mem_iff.mpr (hm j))
  · intro l hl; obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hl
    obtain ⟨n,hc,hs⟩ := hz z hz'
    refine ⟨by simpa using n, ?_, by simpa [List.map_map,Function.comp_def,s] using hs⟩
    rw [cyc_map]; convert hc using 1; rfl
  · have hw' (l : List J) (hl : l ∈ L) : cyc c l = (l.map (fun x => c x (Q x))).sum := by
      rw [cyc_eq_turns,(hL _ hl).2]; simp [Function.comp_def, Function.uncurry]; rfl
    have hcost' : (L.map (cyc c)).sum ≤ Fintype.card V := by
      rw [List.map_congr_left hw']
      have hfin : L.flatten.toFinset = Finset.univ := by ext j; simp [hm]
      rw [← hfin, List.sum_toFinset _ hn] at hcost
      convert hcost using 1; simp [List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def,c,s,t]; rfl
    simp only [List.map_map,List.length_map]
    change (D.map (fun l => cyc (bad _ _) (l.map d))).sum ≤ _
    simp only [cyc_map]
    exact hw.trans (Nat.add_le_add_right hcost' _)

private lemma sum_lower {D : List α} (f : α → ℕ) (n : ℕ) (h : ∀ x ∈ D, n ≤ f x) :
    n * D.length ≤ (D.map f).sum := by
  induction D with
  | nil => simp
  | cons x d ih =>
    have t := ih (fun z hz => h z (.tail _ hz))
    have s := h x (.head _); simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add t s

open scoped Classical in
lemma bipartite_certificate {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) (col : V → Bool) (b : ∀ ⦃v w⦄, G.Adj v w → col v ≠ col w) :
    ∃ D : List (List G.Dart), (D.flatten.map Dart.edge).Nodup ∧
    (∀ e ∈ G.edgeSet, e ∈ D.flatten.map Dart.edge) ∧
    (∀ l ∈ D, l ≠ [] ∧ cyc (gap (·.fst) (·.snd)) l = 0 ∧ (l.map (·.fst)).Nodup) ∧
    D.length ≤ Fintype.card V := by
  obtain ⟨D,hN,hE,hD,hw⟩ := even_certificate G he
  refine ⟨D,hN,hE,hD,?_⟩
  have h₂ : 2 * D.length ≤ (D.map (cyc (bad (·.fst) (·.snd)))).sum := by
    apply sum_lower
    intro l hl
    exact bip_two id _ _ col l (hD l hl).1 (hD l hl).2.1 (fun z _ => b z.adj)
  omega

lemma chain_of_open_zero {V : Type*} (src dst : α → V) (d : α) (l : List α)
    (h : openc (gap src dst) d l = 0) : (d::l).IsChain (fun e f => dst e = src f) := by
  induction l generalizing d with
  | nil => simp
  | cons x l ih =>
    simp only [openc, Nat.add_eq_zero_iff] at h
    exact List.isChain_cons_cons.mpr ⟨by simpa [gap] using h.1, ih _ h.2⟩

/-- Recover an actual graph cycle from any vertex-simple closed chain of darts. -/
lemma walk_of_word {V : Type*} {G : SimpleGraph V} (l : List G.Dart) (h : l ≠ [])
    (hc : cyc (gap (·.fst) (·.snd)) l = 0) (hs : (l.map (·.fst)).Nodup)
    (hed : (l.map Dart.edge).Nodup) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges = l.map Dart.edge := by
  classical
  have hC : ∀ u v, (u,v) ∈ turns l → (u.snd = v.fst) := by
    simpa [gap] using (cyc_eq_zero_iff _ l).mp hc
  have hm : (l.map (·.snd)) = ((l.map (·.fst)).rotate 1) := by
    have heq : ((turns l).map fun i => i.1.snd) = ((turns l).map fun i => i.2.fst) := by
      apply List.map_congr_left; rintro ⟨u,v⟩ h'; exact hC u v h'
    rw [← List.map_rotate]
    conv_lhs => rw [← fst_turns l,List.map_map]
    conv_rhs => rw [← snd_turns l,List.map_map]
    exact heq
  have hN : (l.map (·.snd)).Nodup := by rw [hm]; simpa using hs
  cases l with
  | nil => simp at h
  | cons d l =>
    simp only [cyc,Nat.add_eq_zero_iff] at hc
    have hch := chain_of_open_zero _ _ _ _ hc.1
    have he : ((d::l).getLast h).snd = d.fst := by
      have hh : (d::l).getLast h = l.getLastD d := by cases l <;> simp [List.getLast?_eq_some_getLast]
      rw [hh]; simpa [gap] using hc.2
    let w := Walk.ofDarts (d::l) h hch
    let p : G.Walk d.fst d.fst := w.copy rfl he
    have hds : p.darts = d::l := (Walk.darts_copy w rfl he).trans (Walk.darts_ofDarts h hch)
    have hes : p.edges = (d::l).map Dart.edge := by rw [Walk.edges,hds]
    refine ⟨_,p,⟨⟨⟨hes ▸ hed⟩, fun hnil => ?_⟩,?_⟩,hes⟩
    · rw [hnil] at hds; simp at hds
    · rw [← p.map_snd_darts,hds]; exact hN

open scoped Classical in
/-- Turn a partition into closed dart words into the finite family of its ordinary cycle subgraphs.
This lemma is independent of the chosen vertex order. -/
lemma realize_words {V : Type*} [Fintype V] {G : SimpleGraph V} (D : List (List G.Dart))
    (hn : (D.flatten.map Dart.edge).Nodup) (hE : ∀ e ∈ G.edgeSet, e ∈ D.flatten.map Dart.edge)
    (hD : ∀ l ∈ D, l ≠ [] ∧ cyc (gap (·.fst) (·.snd)) l = 0 ∧ (l.map (·.fst)).Nodup) :
    ∃ S : Finset G.Subgraph, SimpleGraph.IsDecomposition G S ∧
    (∀ H ∈ S, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ H = w.toSubgraph) ∧ S.card ≤ D.length := by
  classical
  rw [List.map_flatten,List.nodup_flatten,List.pairwise_map] at hn
  have hd (i : Fin D.length) := hD D[i] (List.getElem_mem ..)
  choose v w hc he using fun (i : Fin D.length) => walk_of_word D[i] (hd i).1 (hd i).2.1
    (hd i).2.2 (hn.1 _ (List.mem_map_of_mem (List.getElem_mem ..)))
  let P (i : Fin D.length) := (w i).toSubgraph
  let S := Finset.univ.image P
  have edge (i : Fin D.length) (e : Sym2 V) : e ∈ (P i).edgeSet ↔ e ∈ D[i].map Dart.edge := by
    rw [Walk.edgeSet_toSubgraph]; change e ∈ (w i).edges ↔ _; rw [he]
  have hdis (i j : Fin D.length) (hij : i < j) : Disjoint (P i).edgeSet (P j).edgeSet := by
    apply Set.disjoint_left.mpr; intro e h₁ h₂; rw [edge] at h₁ h₂
    exact List.pairwise_iff_getElem.mp hn.2 i.val j.val i.isLt j.isLt hij h₁ h₂
  have hm (H : G.Subgraph) : H ∈ S ↔ ∃ i, P i = H := by simp [S]
  refine ⟨S, ⟨?_,?_⟩, ?_,?_⟩
  · intro A hA B hB hab; obtain ⟨i,rfl⟩ := (hm _).1 hA; obtain ⟨j,rfl⟩ := (hm _).1 hB
    rcases lt_trichotomy i j with h|rfl|h
    · exact hdis i j h
    · exact (hab rfl).elim
    · exact (hdis j i h).symm
  · ext e; simp only [Set.mem_iUnion,exists_prop]
    constructor
    · rintro ⟨H,_,h⟩; exact H.edgeSet_subset h
    · intro ge
      obtain ⟨d,hd,hed⟩ := List.mem_map.mp (hE _ ge)
      obtain ⟨l,hl,hdl⟩ := List.mem_flatten.mp hd
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hl
      exact ⟨P ⟨i,hi⟩,(hm _).2 ⟨_,rfl⟩,(edge _ _).2 (List.mem_map.mpr ⟨d,hdl,hed⟩)⟩
  · intro H hH; obtain ⟨i,rfl⟩ := (hm _).1 hH; exact ⟨v i,w i,hc i,rfl⟩
  · simpa using (Finset.card_image_le (f := P) (s := Finset.univ))

open scoped Classical in
/-- Every bipartite graph of even degrees on n vertices decomposes into at most n simple cycles.
The linear order used to construct the transition system is auxiliary. -/
theorem bipartite_even_linear {V : Type*} [Fintype V] (G : SimpleGraph V)
    (he : ∀ v, Even (G.degree v)) (col : V → Bool) (b : ∀ ⦃v w⦄, G.Adj v w → col v ≠ col w) :
    ∃ S : Finset G.Subgraph, SimpleGraph.IsDecomposition G S ∧
    (∀ H ∈ S, ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ H = w.toSubgraph) ∧
    S.card ≤ Fintype.card V := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨L,hn,hE,hL,hc⟩ := bipartite_certificate G he col b
  obtain ⟨D,hD,hp,hc'⟩ := realize_words L hn hE hL
  exact ⟨D,hD,hp,hc'.trans hc⟩

end CirclePack
