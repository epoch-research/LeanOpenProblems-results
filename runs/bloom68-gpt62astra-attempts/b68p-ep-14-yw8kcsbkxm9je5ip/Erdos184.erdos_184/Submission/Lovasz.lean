import FormalConjecturesUtil

/-!
# Linear path decompositions of finite simple graphs

`path_cycle_partition` gives the linear-size version of Lovász's partition theorem:
its constant is 1, and it uses only paths. `path_partition_all_odd` gives the
sharp bound in the all-odd case. No connectedness or nonemptiness is assumed.

The induction prescribes a multiset of endpoints of the same parity as the
vertex degrees. Every non-isolated vertex except possibly one must have an end.
Delete an edge `xu` at the exceptional vertex `x` (or any edge if there is no
incident exception), moving one prescribed end from `u` to `x`. Now only `u`
can be exceptional. When restoring the edge, all old neighbors of `u` thus
have an end. To move one end back from `x` to `u`, split the paths containing
`u` into their arms. Reversing an arm changes only its edge at `u` and its
exposed end. The chain of such reversals terminates at a path avoiding `u`
which can be extended. At the edgeless base, pairs of equal ends are realized
by singleton words; unused singleton words are discarded at the end.

For background: L. Lovász, *On covering of graphs* (1968). For the terminology
of adding an edge toward a vertex, see also arXiv:1911.04546, Technical Lemmas.
The needed transfer is proved below, including for one-vertex words.
-/

namespace EG184.Lovasz

open Multiset

abbrev Edge := Sym2 ℕ
abbrev Word := List ℕ

/-- Edges traversed by consecutive letters, in order. -/
def edges (w : Word) : List Edge := w.zipWith (fun x y => s(x, y)) w.tail

/-- The multiset of endpoints (used only on nonempty words). -/
def ends (w : Word) : Multiset ℕ := {w.headD 0} + {w.getLastD 0}

private abbrev bag (w : Word) : Multiset Edge := ↑(edges w)
private abbrev Words := Multiset Word
private def Good (D : Words) := ∀ w ∈ D, w ≠ [] ∧ w.Nodup

@[simp] private theorem bag_nil : bag [] = 0 := rfl
@[simp] private theorem bag_one (a : ℕ) : bag [a] = 0 := rfl
private theorem bag_cons (a b : ℕ) (l : Word) : bag (a::b::l) = {s(a,b)} + bag (b::l) := rfl

private theorem bag_snoc (l : Word) (x y : ℕ) :
    bag ((x::l) ++ [y]) = bag (x::l) + {s(l.getLastD x,y)} := by
  induction l generalizing x with
  | nil => simp [bag_cons]
  | cons z l ih =>
    simp only [List.cons_append, bag_cons, List.getLastD_cons] at ih ⊢
    rw [ih]; ac_rfl

@[simp] private theorem bag_reverse (l : Word) : bag l.reverse = bag l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b t =>
      have he : ∀ (q : Word), q ≠ [] → bag (q ++ [a]) = bag q + {s(q.getLastD a,a)} := by
        intro q hq; cases q with
        | nil => contradiction
        | cons c r => simpa only [List.getLastD_cons] using bag_snoc r c a
      rw [List.reverse_cons, he _ (by simp), ih, bag_cons]
      simp [Sym2.eq_swap (a := b) (b := a), add_comm]

private def joinAt (u : ℕ) (p : Word × Word) : Word := p.1.reverse ++ u :: p.2

private theorem bag_joinAt (u : ℕ) (a b : Word) :
    bag (joinAt u (a,b)) = bag (u::a) + bag (u::b) := by
  suffices aux : ∀ (q : Word) (x : ℕ), bag (q ++ x :: b) = bag (q ++ [x]) + bag (x :: b) by
    rw [joinAt, aux]; simp [← List.reverse_cons]
  intro q
  induction q with
  | nil => simp
  | cons c q ih =>
    intro x
    cases q with
    | nil => simp [bag_cons]
    | cons d r =>
      simpa only [List.cons_append, bag_cons, add_assoc] using congrArg ({s(c,d)} + ·) (ih x)

private theorem ends_joinAt (u : ℕ) (a b : Word) :
    ends (joinAt u (a,b)) = {a.getLastD u} + {b.getLastD u} := by
  simp [ends, joinAt, List.getLast?_cons, Option.or]; cases a.getLast? <;> rfl

/- Each nonempty arm at `u` gives a port `(near, far)`. Reversing an arm
exchanges its incident edge at `u` and its contribution to the endpoint multiset. -/
private abbrev Port := ℕ × ℕ
private def armPort (u : ℕ) (l : Word) : Multiset Port :=
  if l = [] then 0 else {(l.headD u, l.getLastD u)}
private def fixedEnd (u : ℕ) (l : Word) : Multiset ℕ := if l = [] then {u} else 0
private def near (S : Finset ℕ) (p : Port) := if p.1 ∈ S then p.2 else p.1
private def far (S : Finset ℕ) (p : Port) := if p.1 ∈ S then p.1 else p.2
private def turn (u : ℕ) (S : Finset ℕ) (l : Word) := if l.headD u ∈ S then l.reverse else l
private def star (u : ℕ) (t : Multiset ℕ) := t.map (fun v => s(u,v))

private theorem turn_perm (u : ℕ) (S : Finset ℕ) (l : Word) : (turn u S l).Perm l := by
  unfold turn; split <;> simp [List.reverse_perm]

private theorem bag_arm (u : ℕ) (S : Finset ℕ) (l : Word) :
    bag (u :: turn u S l) = bag l + star u ((armPort u l).map (near S)) := by
  have ht : ∀ t : Word, t ≠ [] → bag (u :: t) = bag t + {s(u,t.headD u)} := by
    intro t h; cases t with
    | nil => contradiction
    | cons a r => simp [bag_cons, add_comm]
  by_cases hn : l = []
  · subst l; simp [turn, armPort, star]
  by_cases hs : l.headD u ∈ S
  · rw [turn, if_pos hs, ht _ (by simpa using hn)]
    simp [List.headD_eq_head?_getD] at hs; simp [armPort, hn, star, near, hs]
  · rw [turn, if_neg hs, ht _ hn]; simp [List.headD_eq_head?_getD] at hs; simp [armPort, hn, star, near, hs]

private theorem ends_arm (u : ℕ) (S : Finset ℕ) (l : Word) :
    ({(turn u S l).getLastD u} : Multiset ℕ) = fixedEnd u l + (armPort u l).map (far S) := by
  by_cases hn : l = []
  · subst l; simp [turn, fixedEnd, armPort]
  by_cases hs : l.headD u ∈ S
  · rw [turn, if_pos hs]; simp [List.headD_eq_head?_getD] at hs; simp [fixedEnd, hn, armPort, far, hs]
  · rw [turn, if_neg hs]; simp [List.headD_eq_head?_getD] at hs; simp [fixedEnd, hn, armPort, far, hs]

private abbrev Fans := Multiset (Word × Word)
private def turned (u : ℕ) (S : Finset ℕ) (p : Word × Word) :=
  joinAt u (turn u S p.1, turn u S p.2)
private def ports (u : ℕ) (P : Fans) := P.bind (fun p => armPort u p.1 + armPort u p.2)
private def inner (P : Fans) := P.bind (fun p => bag p.1 + bag p.2)
private def fixed (u : ℕ) (P : Fans) := P.bind (fun p => fixedEnd u p.1 + fixedEnd u p.2)

@[simp] private theorem near_empty : near ∅ = Prod.fst := by funext p; simp [near]
@[simp] private theorem far_empty : far ∅ = Prod.snd := by funext p; simp [far]
@[simp] private theorem turned_empty (u : ℕ) : turned u ∅ = joinAt u := by funext p; simp [turned, turn]

private theorem bags_turned (u : ℕ) (S : Finset ℕ) (P : Fans) :
    (P.map (turned u S)).bind bag = inner P + star u ((ports u P).map (near S)) := by
  induction P using Multiset.induction with
  | empty => simp [inner, ports, star]
  | cons p P ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, ih, turned, bag_joinAt, bag_arm,
      inner, ports, star, Multiset.map_add, Multiset.cons_bind]; ac_rfl

private theorem ends_turned (u : ℕ) (S : Finset ℕ) (P : Fans) :
    (P.map (turned u S)).bind ends = fixed u P + (ports u P).map (far S) := by
  induction P using Multiset.induction with
  | empty => simp [fixed, ports]
  | cons p P ih =>
    simp only [Multiset.map_cons, Multiset.cons_bind, ih, turned, ends_joinAt, ends_arm,
      fixed, ports, Multiset.map_add, Multiset.cons_bind]; ac_rfl

private theorem turned_perm (u : ℕ) (S : Finset ℕ) (p : Word × Word) :
    (turned u S p).Perm (joinAt u p) := by
  exact ((List.reverse_perm _).trans ((turn_perm u S p.1).trans (List.reverse_perm _).symm)).append ((turn_perm u S p.2).cons u)

private theorem splitAtPivot (u : ℕ) (D : Words) :
    ∃ (F : Words) (P : Fans), D = F + P.map (joinAt u) ∧ ∀ w ∈ F, u ∉ w := by
  induction D using Multiset.induction with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons w D ih =>
    obtain ⟨F,P,rfl,hF⟩ := ih
    by_cases hu : u ∈ w
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
      exact ⟨F,(a.reverse,b)::ₘP, by simp [joinAt, Multiset.add_cons], hF⟩
    · exact ⟨w::ₘF,P, by simp, by simpa using And.intro hu hF⟩

/-- Augmenting chain of ports. Starting at a missing base `x`, try an arm
ending at `x`. Its old base `z` becomes the next request. It is fresh because
the old bases were distinct, and removing this arm loses only a tip at `x`. -/
private theorem route (B : Multiset Port) (f : Multiset ℕ) (x : ℕ)
    (hd : (B.map Prod.fst).Nodup) (hm : x ∉ B.map Prod.fst)
    (he : ∀ z ∈ x ::ₘ B.map Prod.fst, z ∈ f ∨ z ∈ B.map Prod.snd) :
    ∃ (S : Finset ℕ) (y : ℕ), y ∈ f ∧
      y ::ₘ B.map (near S) = x ::ₘ B.map Prod.fst ∧
      x ::ₘ B.map (far S) = y ::ₘ B.map Prod.snd := by
  induction B using Multiset.strongInductionOn generalizing x with
  | _ B ih =>
    by_cases hxf : x ∈ f
    · exact ⟨∅, x, hxf, by simp, by simp⟩
    obtain ⟨⟨z,t⟩, hp, rfl⟩ := Multiset.mem_map.mp ((he x (by simp)).resolve_left hxf)
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hp
    simp only [Multiset.map_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hd hm he
    obtain ⟨S,y,hy,hb,ht⟩ := ih B (lt_cons_self ..) z hd.2 hd.1 (by
      intro a ha
      have ha' : a = z ∨ a ∈ B.map Prod.fst := Multiset.mem_cons.mp ha
      have ha₁ : a ≠ t := by rintro rfl; exact ha'.elim hm.1 hm.2
      rcases he a (Or.inr ha') with hf | hh
      · exact Or.inl hf
      · exact Or.inr (hh.resolve_left ha₁))
    have zn (p : Port) (hp : p ∈ B) : p.1 ≠ z := by
      intro hh; exact hd.1 (hh ▸ Multiset.mem_map_of_mem Prod.fst hp)
    have hn : B.map (near (insert z S)) = B.map (near S) :=
      Multiset.map_congr rfl (fun p hp => by simp [near, zn p hp])
    have hf : B.map (far (insert z S)) = B.map (far S) :=
      Multiset.map_congr rfl (fun p hp => by simp [far, zn p hp])
    refine ⟨insert z S,y,hy,?_,?_⟩
    · simp only [Multiset.map_cons, hn, near, Finset.mem_insert_self, if_true]
      rw [Multiset.cons_swap y t, hb]
    · simp only [Multiset.map_cons, hf, far, Finset.mem_insert_self, if_true]
      rw [ht, Multiset.cons_swap t y]

private theorem good_add {F H : Words} : Good (F+H) ↔ Good F ∧ Good H := by
  simp [Good, or_imp, forall_and]; tauto

@[simp] private theorem star_cons (u v : ℕ) (t : Multiset ℕ) :
    star u (v ::ₘ t) = s(u,v) ::ₘ star u t := Multiset.map_cons ..

private theorem mem_fixed {u v : ℕ} {P : Fans} (h : v ∈ fixed u P) : v = u := by
  obtain ⟨p,_,hp⟩ := Multiset.mem_bind.mp h
  have one (l : Word) (hl : v ∈ fixedEnd u l) : v = u := by
    unfold fixedEnd at hl; split at hl
    · simpa using hl
    · simp at hl
  exact (Multiset.mem_add.mp hp).elim (one _) (one _)

private theorem extend_free (F : Words) (u y : ℕ) (hF : Good F)
    (havoid : ∀ w ∈ F, u ∉ w) (hy : y ∈ F.bind ends) :
    ∃ G : Words, Good G ∧ G.bind bag = s(u,y) ::ₘ F.bind bag ∧
      y ::ₘ G.bind ends = u ::ₘ F.bind ends := by
  obtain ⟨w,hw,hyend⟩ := Multiset.mem_bind.mp hy
  have hg := hF w hw
  have hu := havoid w hw
  obtain ⟨H,rfl⟩ := Multiset.exists_cons_of_mem hw
  have orient : ∃ q : Word, q.headD 0 = y ∧ q.Perm w ∧ bag q = bag w ∧ ends q = ends w := by
    rcases (show y = w.headD 0 ∨ y = w.getLastD 0 by simpa [ends] using hyend) with h | h
    · exact ⟨w,h.symm,.refl _,rfl,rfl⟩
    · exact ⟨w.reverse,by simpa using h.symm,List.reverse_perm _,bag_reverse _,by simp [ends, add_comm]⟩
  obtain ⟨q,hq,perm,be,te⟩ := orient
  cases q with
  | nil => exact False.elim (hg.1 (by simpa using perm.symm))
  | cons a r =>
    change a = y at hq; subst a
    refine ⟨(u::y::r)::ₘH,?_,?_,?_⟩
    · intro l hl; rcases Multiset.mem_cons.mp hl with rfl | h
      · exact ⟨by simp,List.nodup_cons.mpr ⟨fun h => hu (perm.mem_iff.mp h),perm.nodup_iff.mpr hg.2⟩⟩
      · exact hF l (Multiset.mem_cons_of_mem h)
    · simp only [Multiset.cons_bind, bag_cons, be, Multiset.singleton_add, Multiset.cons_add]
    · simp only [Multiset.cons_bind]
      rw [← te]
      simp only [ends, List.headD_cons, List.getLastD_eq_getLast?,
        List.getLast?_cons_cons, ← Multiset.singleton_add]; ac_rfl

/-- Insert the missing edge `ux`, transferring a path end from `x` to `u`.
It suffices that every old neighbor of `u` has an endpoint. -/
private theorem transfer (D : Words) (u x : ℕ) (hD : Good D)
    (hnd : (D.bind bag).Nodup) (hloop : s(u,u) ∉ D.bind bag)
    (hux : u ≠ x) (hm : s(u,x) ∉ D.bind bag) (hx : x ∈ D.bind ends)
    (hN : ∀ y, s(u,y) ∈ D.bind bag → y ∈ D.bind ends) :
    ∃ D' : Words, Good D' ∧ D'.bind bag = s(u,x) ::ₘ D.bind bag ∧
      x ::ₘ D'.bind ends = u ::ₘ D.bind ends := by
  obtain ⟨F,P,hFP,hfree⟩ := splitAtPivot u D
  let B := ports u P
  have heq : D.bind bag = F.bind bag + (inner P + star u (B.map Prod.fst)) := by
    rw [hFP, Multiset.add_bind]
    simpa [B] using congrArg (F.bind bag + ·) (bags_turned u ∅ P)
  have htq : D.bind ends = F.bind ends + (fixed u P + B.map Prod.snd) := by
    rw [hFP, Multiset.add_bind]
    simpa [B] using congrArg (F.bind ends + ·) (ends_turned u ∅ P)
  have hle : star u (B.map Prod.fst) ≤ D.bind bag := by
    rw [heq]; exact le_trans le_add_self le_add_self
  have hmemb (y : ℕ) (hy : y ∈ B.map Prod.fst) : s(u,y) ∈ D.bind bag :=
    mem_of_le hle (Multiset.mem_map_of_mem _ hy)
  have hndB : (B.map Prod.fst).Nodup :=
    (Multiset.nodup_map_iff_of_injective (fun _ _ => Sym2.congr_right.mp)).mp (nodup_of_le hle hnd)
  obtain ⟨S,y,hy,hb,ht⟩ := route B (F.bind ends) x hndB (fun h => hm (hmemb _ h)) (by
    intro z hz
    have hzu : z ≠ u := by rcases mem_cons.mp hz with rfl | h; exacts [hux.symm, fun h' => hloop (h' ▸ hmemb _ h)]
    have hend : z ∈ D.bind ends := by rcases mem_cons.mp hz with rfl | h; exacts [hx, hN _ (hmemb _ h)]
    rw [htq] at hend
    rcases mem_add.mp hend with h | h
    · exact Or.inl h
    · exact Or.inr ((mem_add.mp h).resolve_left (fun hh => hzu (mem_fixed hh))))
  have hg := good_add.mp (hFP ▸ hD)
  obtain ⟨G,hG,heG,htG⟩ := extend_free F u y hg.1 hfree hy
  refine ⟨G + P.map (turned u S),good_add.mpr ⟨hG,?_⟩,?_,?_⟩
  · intro w hw; obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hw
    have hh := hg.2 _ (Multiset.mem_map_of_mem _ hp)
    exact ⟨by simp [turned, joinAt],(turned_perm ..).nodup_iff.mpr hh.2⟩
  · have h := congrArg (star u) hb
    rw [Multiset.add_bind, heG, bags_turned, heq]
    simp only [star_cons] at h
    simp only [← Multiset.singleton_add] at h
    simp only [← Multiset.singleton_add]
    change _ + (inner P + star u (B.map (near S))) = _
    calc
      _ = F.bind bag + inner P + ({s(u,y)} + star u (B.map (near S))) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  · rw [Multiset.add_bind, ends_turned, htq]
    simp only [← Multiset.singleton_add] at htG ht ⊢
    change {x} + (G.bind ends + (fixed u P + B.map (far S))) = _
    calc
      _ = fixed u P + G.bind ends + ({x} + B.map (far S)) := by ac_rfl
      _ = fixed u P + B.map Prod.snd + ({y} + G.bind ends) := by rw [ht]; ac_rfl
      _ = _ := by rw [htG]; ac_rfl

private abbrev deg (E : Multiset Edge) (a : ℕ) := E.countP (a ∈ ·)

private theorem empty_realize (T : Multiset ℕ) (hp : ∀ a, T.count a % 2 = 0) :
    ∃ D : Words, Good D ∧ D.bind bag = 0 ∧ D.bind ends = T := by
  induction T using Multiset.strongInductionOn with
  | _ T ih =>
    rcases eq_or_ne T 0 with rfl | hn
    · exact ⟨0, by simp [Good], by simp, by simp⟩
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero hn
    obtain ⟨R,rfl⟩ := exists_cons_of_mem ha
    have hpa := hp a
    simp only [count_cons_self] at hpa
    obtain ⟨R,rfl⟩ := exists_cons_of_mem (count_pos.mp (show 0 < R.count a by omega))
    obtain ⟨D,hD,he,ht⟩ := ih R ((lt_cons_self ..).trans (lt_cons_self ..)) (by
      intro b; specialize hp b
      by_cases h : b = a <;> simp [h] at hp ⊢ <;> omega)
    refine ⟨[a] ::ₘ D, ?_, by simpa using he, ?_⟩
    · simpa [Good] using hD
    · simp [ends, ht, Multiset.singleton_add]

/-- Pick an edge whose deletion will transfer the possible missing end from
`x` to `u`. Isolated vertices need no endpoint to run a transfer. -/
private theorem pick_edge (E : Multiset Edge) (T : Multiset ℕ)
    (hne : E ≠ 0) (hl : ∀ v, s(v,v) ∉ E)
    (hz : ∃ h : ℕ, ∀ a b : ℕ, s(a,b) ∈ E → a ≠ h → a ∈ T) :
    ∃ u x : ℕ, s(u,x) ∈ E ∧ u ≠ x ∧ u ∈ T ∧
      ∀ a b : ℕ, s(a,b) ∈ E → a ≠ x → a ∈ T := by
  obtain ⟨h,H⟩ := hz
  by_cases inc : ∃ v : ℕ, s(v,h) ∈ E
  · obtain ⟨u,hu⟩ := inc
    have ne : u ≠ h := by rintro rfl; exact hl _ hu
    exact ⟨u,h,hu,ne,H u h hu ne,H⟩
  · have all (a b : ℕ) (he : s(a,b) ∈ E) : a ∈ T :=
      H a b he (fun e => inc ⟨b, by rwa [← e, Sym2.eq_swap (a := b) (b := a)]⟩)
    obtain ⟨e,he⟩ := exists_mem_of_ne_zero hne
    induction e using Sym2.inductionOn with
    | _ u x => exact ⟨u,x,he,fun h => hl _ (h ▸ he),all _ _ he,fun a b h _ => all a b h⟩

/-- Endpoint realization, allowing trivial words. At non-isolated vertices
there may be at most one exception to positivity of the prescribed counts. -/
private theorem realize (E : Multiset Edge) (T : Multiset ℕ) (hE : E.Nodup)
    (hl : ∀ v, s(v,v) ∉ E) (hp : ∀ a, T.count a % 2 = deg E a % 2)
    (hz : ∃ h : ℕ, ∀ a b : ℕ, s(a,b) ∈ E → a ≠ h → a ∈ T) :
    ∃ D : Words, Good D ∧ D.bind bag = E ∧ D.bind ends = T := by
  induction E using Multiset.strongInductionOn generalizing T with
  | _ E ih =>
    rcases eq_or_ne E 0 with rfl | hn
    · exact empty_realize _ (by simpa [deg] using hp)
    obtain ⟨u,x,he,hux,hu,H⟩ := pick_edge E T hn hl hz
    obtain ⟨R,rfl⟩ := exists_cons_of_mem he
    obtain ⟨U,rfl⟩ := exists_cons_of_mem hu
    have hr := nodup_cons.mp hE
    have hlR (v : ℕ) : s(v,v) ∉ R := fun h => hl _ (mem_cons_of_mem h)
    have hprior (a b : ℕ) (h : s(a,b) ∈ R) (ha : a ≠ u) : a ∈ x ::ₘ U := by
      by_cases hh : a = x
      · simp [hh]
      · exact mem_cons_of_mem ((mem_cons.mp (H a b (mem_cons_of_mem h) hh)).resolve_left ha)
    obtain ⟨D,hD,heD,htD⟩ := ih R (lt_cons_self ..) (x ::ₘ U) hr.2 hlR (by
      intro a; specialize hp a
      simp only [deg, count_cons, countP_cons, Sym2.mem_iff] at hp ⊢
      by_cases h₁ : a = u <;> by_cases h₂ : a = x <;> simp_all <;> omega) ⟨u,hprior⟩
    obtain ⟨D',hg,he',ht'⟩ := transfer D u x hD (heD ▸ hr.2) (heD ▸ hlR u) hux
      (heD ▸ hr.1) (by simp [htD]) (by
        intro y hy
        rw [htD]; rw [heD] at hy
        exact hprior y u (Sym2.eq_swap (a := u) (b := y) ▸ hy) (fun h => hlR _ (h ▸ hy)))
    refine ⟨D',hg,heD ▸ he',?_⟩
    rw [htD, Multiset.cons_swap u x] at ht'
    exact (cons_inj_right _).mp ht'

/-- Both vertices of every edge belong to `A`. Isolated vertices are allowed. -/
def Supported (A : Finset ℕ) (E : Finset Edge) : Prop := ∀ e ∈ E, ∀ v ∈ e, v ∈ A

/-- A finite edge set has no loops. -/
def Loopless (E : Finset Edge) : Prop := ∀ v : ℕ, s(v,v) ∉ E

/-- Number of edges containing the vertex. -/
def degree (E : Finset Edge) (v : ℕ) : ℕ := (E.filter (v ∈ ·)).card

/-- An open simple path with at least one edge. -/
def IsPathWord (A : Finset ℕ) (w : Word) : Prop :=
  2 ≤ w.length ∧ w.Nodup ∧ ∀ x ∈ w, x ∈ A

/-- A simple cycle, written with its first vertex repeated at the end. -/
def IsCycleWord (A : Finset ℕ) (w : Word) : Prop :=
  ∃ a : ℕ, ∃ l : Word, w = (a::l) ++ [a] ∧ 3 ≤ (a::l).length ∧
    (a::l).Nodup ∧ ∀ x ∈ a::l, x ∈ A

/-- The two ends, with multiplicity. -/
def endpoints (w : Word) : List ℕ := [w.headD 0, w.getLastD 0]

private theorem deg_eq (E : Finset Edge) (v : ℕ) : deg E.val v = degree E v :=
  Multiset.countP_eq_card_filter ..

private def evenVerts (A : Finset ℕ) (E : Finset Edge) : Finset ℕ :=
  A.filter (fun x => Even (degree E x))

private theorem decomp_with_dummies (A : Finset ℕ) (E : Finset Edge) (hA : Supported A E)
    (hl : Loopless E) : ∃ D : Words, Good D ∧ D.bind bag = E.val ∧
      D.bind ends = A.val + (evenVerts A E).val := by
  refine realize _ _ E.nodup hl (fun a => ?_) ⟨0, fun a b hab _ => ?_⟩
  · have cnt (s : Finset ℕ) : s.val.count a = if a ∈ s then 1 else 0 := by
      split_ifs with h
      · exact count_eq_one_of_mem s.nodup h
      · exact count_eq_zero_of_notMem h
    rw [count_add, cnt, cnt, deg_eq]
    by_cases ha : a ∈ A
    · by_cases he : Even (degree E a) <;> simp [evenVerts, ha, he] <;> simp_all [Nat.even_iff]
    · have H : deg E.val a = 0 := Multiset.countP_eq_zero.mpr
          (fun e he hae => ha (hA e he a hae))
      simp [evenVerts, ha, ← deg_eq, H]
  · exact mem_add.mpr (Or.inl (hA _ hab a (by simp)))

private theorem vertex_on_edge {w : Word} (hlen : 2 ≤ w.length) {x : ℕ} (hx : x ∈ w) :
    ∃ e ∈ bag w, x ∈ e := by
  induction w with
  | nil => simp at hlen
  | cons a l ih =>
    cases l with
    | nil => simp at hlen
    | cons b r =>
      by_cases h : x = a ∨ x = b
      · exact ⟨s(a,b),by simp [bag_cons],Sym2.mem_iff.mpr h⟩
      have hr : x ∈ r := by simpa [not_or.mp h |>.1, not_or.mp h |>.2] using hx
      obtain ⟨e,he,hxe⟩ := ih (by cases r <;> simp_all) (List.mem_cons_of_mem _ hr)
      exact ⟨e,by rw [bag_cons]; exact Multiset.mem_add.mpr (Or.inr he),hxe⟩

private theorem path_of_long {A : Finset ℕ} {E : Finset Edge} {D : Words}
    (hA : Supported A E) (hg : Good D) (he : D.bind bag = E.val)
    {w : Word} (hw : w ∈ D) (hl : 2 ≤ w.length) : IsPathWord A w := by
  refine ⟨hl,(hg w hw).2,fun v hv => ?_⟩
  obtain ⟨e,hm,hv⟩ := vertex_on_edge hl hv
  have h : e ∈ D.bind bag := Multiset.mem_bind.mpr ⟨w,hw,hm⟩
  exact hA e (he ▸ h : e ∈ E.val) v hv

private theorem trim_edges (D : Words) :
    (D.filter (fun w => 2 ≤ w.length)).bind bag = D.bind bag := by
  induction D using Multiset.induction with
  | empty => simp
  | cons w D ih =>
    by_cases h : 2 ≤ w.length
    · simp [Multiset.filter_cons_of_pos, h, ih]
    · have hb : bag w = 0 := by
        cases w with
        | nil => rfl
        | cons a l => cases l with
          | nil => rfl
          | cons b r => simp at h
      simp [Multiset.filter_cons_of_neg, h, ih, hb]

private theorem ends_card (D : Words) : (D.bind ends).card = 2 * D.card := by
  induction D using Multiset.induction with
  | empty => simp
  | cons w D ih => rw [Multiset.cons_bind, card_add, ih]; simp [ends]; omega

private theorem edges_toList (D : Words) : (↑(D.toList.flatMap edges) : Multiset Edge) = D.bind bag := by
  rw [← Multiset.coe_bind, Multiset.coe_toList]

private theorem endpoints_toList (D : Words) :
    (↑(D.toList.flatMap endpoints) : Multiset ℕ) = D.bind ends := by
  rw [← Multiset.coe_bind, Multiset.coe_toList]; rfl

/-- A linear path partition with bounded endpoint load: at most one end at an
odd vertex and at most two at an even vertex. -/
theorem path_partition_with_endpoint_bound (A : Finset ℕ) (E : Finset Edge) (hA : Supported A E) (hl : Loopless E) :
    ∃ D : List Word, (∀ w ∈ D, IsPathWord A w) ∧
      (↑(D.flatMap edges) : Multiset Edge) = E.val ∧
      (↑(D.flatMap endpoints) : Multiset ℕ) ≤ A.val + (A.filter (fun x => Even (degree E x))).val ∧
      2 * D.length ≤ A.card + (A.filter (fun x => Even (degree E x))).card := by
  obtain ⟨D,hg,he,ht⟩ := decomp_with_dummies A E hA hl
  let F := D.filter (fun w => 2 ≤ w.length)
  refine ⟨F.toList,?_,(edges_toList F).trans ((trim_edges D).trans he),?_,?_⟩
  · intro w hw; have hh := Multiset.mem_filter.mp (Multiset.mem_toList.mp hw : w ∈ F)
    exact path_of_long hA hg he hh.1 hh.2
  · have mono {G H : Words} (h : G ≤ H) : G.bind ends ≤ H.bind ends := by
      obtain ⟨R,rfl⟩ := exists_add_of_le h
      rw [Multiset.add_bind]; exact le_self_add
    rw [endpoints_toList]; change F.bind ends ≤ A.val + (evenVerts A E).val
    rw [← ht]; exact mono (Multiset.filter_le ..)
  · have hc := congrArg Multiset.card ht
    rw [ends_card, Multiset.card_add, Finset.card_val, Finset.card_val] at hc
    have hf := Multiset.card_le_card (Multiset.filter_le (fun w : Word => 2 ≤ w.length) D)
    rw [Multiset.length_toList]; dsimp [F, evenVerts] at *; omega

/-- There are at most half the number of odd vertices plus the number of
even vertices many nontrivial simple paths. -/
theorem path_partition (A : Finset ℕ) (E : Finset Edge) (hA : Supported A E) (hl : Loopless E) :
    ∃ D : List Word, (∀ w ∈ D, IsPathWord A w) ∧
      (↑(D.flatMap edges) : Multiset Edge) = E.val ∧
      2 * D.length ≤ A.card + (A.filter (fun x => Even (degree E x))).card := by
  obtain ⟨D,hD,he,_,hc⟩ := path_partition_with_endpoint_bound A E hA hl
  exact ⟨D,hD,he,hc⟩

/-- Path-and-cycle interface with absolute constant `C = 1`. In fact all
pieces in this construction may be taken to be open paths. -/
theorem path_cycle_partition (A : Finset ℕ) (E : Finset Edge) (hA : Supported A E) (hl : Loopless E) :
    ∃ D : List Word, (∀ w ∈ D, IsPathWord A w ∨ IsCycleWord A w) ∧
      (↑(D.flatMap edges) : Multiset Edge) = E.val ∧ D.length ≤ A.card := by
  obtain ⟨D,hD,he,hc⟩ := path_partition A E hA hl
  exact ⟨D,fun w hw => Or.inl (hD w hw),he,by
    have := Finset.card_filter_le A (fun x => Even (degree E x)); omega⟩

/-- The all-odd case: every vertex occurs *exactly once* in the concatenated
list of endpoints. There are exactly `A.card / 2` nontrivial paths. -/
theorem path_partition_all_odd (A : Finset ℕ) (E : Finset Edge) (hA : Supported A E)
    (hl : Loopless E) (hodd : ∀ x ∈ A, Odd (degree E x)) :
    ∃ D : List Word, (∀ w ∈ D, IsPathWord A w) ∧
      (↑(D.flatMap edges) : Multiset Edge) = E.val ∧
      (↑(D.flatMap endpoints) : Multiset ℕ) = A.val ∧ 2 * D.length = A.card := by
  obtain ⟨D,hg,he,ht⟩ := decomp_with_dummies A E hA hl
  have hzero : evenVerts A E = ∅ := by
    ext x; simp only [evenVerts, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun h => Nat.not_even_iff_odd.mpr (hodd x h)
  rw [hzero] at ht; simp only [Finset.empty_val, add_zero] at ht
  refine ⟨D.toList,?_,(edges_toList D).trans he,(endpoints_toList D).trans ht,?_⟩
  · intro w hw; have hw' := Multiset.mem_toList.mp hw
    apply path_of_long hA hg he hw'
    cases w with
    | nil => exact False.elim ((hg _ hw').1 rfl)
    | cons a l => cases l with
      | cons b r => simp
      | nil =>
        obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hw'
        have hc := congrArg (Multiset.count a) ht
        have hn := Multiset.nodup_iff_count_le_one.mp A.nodup a
        simp [ends] at hc; omega
  · simpa [← ends_card, ← Finset.card_val, Multiset.length_toList] using congrArg Multiset.card ht

end EG184.Lovasz
