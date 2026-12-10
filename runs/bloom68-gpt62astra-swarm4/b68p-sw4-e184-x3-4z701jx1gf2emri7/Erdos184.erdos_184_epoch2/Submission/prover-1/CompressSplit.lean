import Submission.CompressDefs

/-!
# Protected replacement in an abstract circuit

All permutations in this file are permutations of the arc tokens themselves, including
marks and orientation. No lower bound of three is imposed on an intermediate circuit.
-/

namespace Erdos184.Local

universe u v
variable {V : Type u} {I : Type v}

private theorem chainJoin {x y z : V} {p q : List (Arc V I)} (hp : Chain x p y)
    (hq : Chain y q z) : Chain x (p ++ q) z := by
  induction hp with
  | nil => exact hq
  | cons a hx _ ih => exact .cons a hx (ih hq)

private theorem chainCut {x y : V} {p q : List (Arc V I)} {a : Arc V I}
    (h : Chain x (p ++ a :: q) y) : Chain x p a.src ∧ Chain a.src (a :: q) y := by
  induction p generalizing x with
  | nil =>
    cases h with
    | cons _ hx ht => exact ⟨.nil _, .cons a hx ht⟩
  | cons b p ih =>
    cases h with
    | cons _ hx ht =>
      obtain ⟨hu, hv⟩ := ih ht
      exact ⟨.cons b hx hu, hv⟩

private theorem chainTail {x y : V} {a : Arc V I} {t : List (Arc V I)}
    (h : Chain x (a :: t) y) : Chain a.dst t y := by
  cases h with | cons _ he ht => rwa [he]

private structure Leg (x : V) (p : List (Arc V I)) (y : V) : Prop where
  chain : Chain x p y
  simple : (points p y).Nodup

private theorem Leg.end_not_src {x y : V} {p : List (Arc V I)} (h : Leg x p y) :
    y ∉ p.map Arc.src := fun hy => (List.nodup_append.mp h.simple).2.2 y hy y (by simp) rfl

private theorem Leg.cut {x y : V} {p q : List (Arc V I)} {a : Arc V I}
    (h : Leg x (p ++ a :: q) y) : Leg x p a.src ∧ Leg a.src (a :: q) y := by
  obtain ⟨hp,hq⟩ := chainCut h.chain
  have hs : (p.map Arc.src ++ (a.src :: points q y)).Nodup := by
    simpa [points, List.append_assoc] using h.simple
  obtain ⟨h₁,h₂,h₃⟩ := List.nodup_append.mp hs
  refine ⟨⟨hp, List.nodup_append.mpr ⟨h₁, by simp, ?_⟩⟩, ⟨hq,h₂⟩⟩
  intro w hw t ht
  obtain rfl := List.mem_singleton.mp ht
  exact h₃ _ hw _ (by simp)

private theorem cutAt {x y z : V} {p : List (Arc V I)} (h : Leg x p y)
    (hz : z ∈ p.map Arc.src) (hne : z ≠ x) :
    ∃ (u : List (Arc V I)) (a : Arc V I) (t : List (Arc V I)),
      p = u ++ a :: t ∧ a.src = z ∧ u ≠ [] ∧ Leg x u z ∧ Leg z (a :: t) y := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  obtain ⟨u, t, rfl, _⟩ := List.eq_append_cons_of_mem ha
  obtain ⟨h₁,h₂⟩ := h.cut
  refine ⟨u,a,t,rfl,rfl,?_,h₁,h₂⟩
  rintro rfl
  have hc := h₁.chain
  cases hc
  exact hne rfl

/-- At every common source on `q`, the cut leaves at least `front` arcs on its
left and at least `back` arcs on its right. -/
private def Guard (p q : List (Arc V I)) (front back : ℕ) : Prop :=
  ∀ (u : List (Arc V I)) (a : Arc V I) (t : List (Arc V I)),
    q = u ++ a :: t → a.src ∈ p.map Arc.src → front ≤ u.length ∧ back ≤ (a :: t).length

private theorem guardPrefix {p₁ p₂ q₁ q₂ : List (Arc V I)} {f b : ℕ}
    (h : Guard (p₁ ++ p₂) (q₁ ++ q₂) f b) : Guard p₂ q₁ f 0 := by
  intro u a t he hm
  exact ⟨(h u a (t ++ q₂) (by simp [he, List.append_assoc])
    (by simp [List.map_append, hm])).1, Nat.zero_le _⟩

private theorem guardSuffix {p₁ p₂ q₁ q₂ : List (Arc V I)} {f b : ℕ}
    (h : Guard (p₁ ++ p₂) (q₁ ++ q₂) f b) : Guard p₁ q₂ 0 b := by
  intro u a t he hm
  exact ⟨Nat.zero_le _, (h (q₁ ++ u) a t (by simp [he, List.append_assoc])
    (by simp [List.map_append, hm])).2⟩

/-- In a genuine split, the two witnesses occur in separate sublists of the result.
This distinguishes their positions without requiring decidable equality on the marks. -/
private def SplitWitness (p q : List (Arc V I)) (f b : ℕ) (cs : List (List (Arc V I))) : Prop :=
  cs = [p ++ q] ∨ ∃ ds es d e, cs = ds ++ es ∧ d ∈ ds ∧ e ∈ es ∧ f ≤ d.length ∧ b ≤ e.length

private theorem frontWitness {p q : List (Arc V I)} {cs : List (List (Arc V I))} {f b : ℕ}
    (h : SplitWitness p q f b cs) (hf : f ≤ q.length) : ∃ d ∈ cs, f ≤ d.length := by
  rcases h with rfl | ⟨ds,es,d,e,rfl,hd,_,hl,_⟩
  · exact ⟨p ++ q, by simp, by simp only [List.length_append]; omega⟩
  · exact ⟨d, List.mem_append_left es hd, hl⟩

private theorem backWitness {p q : List (Arc V I)} {cs : List (List (Arc V I))} {f b : ℕ}
    (h : SplitWitness p q f b cs) (hb : b ≤ q.length) : ∃ e ∈ cs, b ≤ e.length := by
  rcases h with rfl | ⟨ds,es,d,e,rfl,_,he,_,hr⟩
  · exact ⟨p ++ q, by simp, by simp only [List.length_append]; omega⟩
  · exact ⟨e, List.mem_append_right ds he, hr⟩

/-- Split two oppositely directed simple chains. Each child contains a *nonempty*
piece of `p`, giving the count bound without counting repeated vertices. -/
private theorem splitLegs {x y : V} {p q : List (Arc V I)} {f b : ℕ}
    (hp : Leg x p y) (hq : Leg y q x) (hne : p ≠ []) (hg : Guard p q f b) :
    ∃ cs : List (List (Arc V I)), (∀ c ∈ cs, Circuit c) ∧ cs.flatten.Perm (p ++ q) ∧
      cs.length ≤ p.length ∧ SplitWitness p q f b cs := by
  classical
  by_cases hcol : ∃ z, z ∈ p.map Arc.src ∧ z ∈ q.map Arc.src
  · obtain ⟨z,hzp,hzq⟩ := hcol
    obtain ⟨s,a,t,rfl,ha,hs,h₁,h₂⟩ := cutAt hp hzp (fun e => hq.end_not_src (e ▸ hzq))
    obtain ⟨u,d,v,rfl,hd,_,k₁,k₂⟩ := cutAt hq hzq (fun e => hp.end_not_src (e ▸ hzp))
    have hlen := hg u d v rfl (hd ▸ hzp)
    have ht : (a :: t).length < (s ++ a :: t).length := by
      have := List.length_pos_iff.mpr hs
      simp only [List.length_append]; omega
    have hlt : s.length < (s ++ a :: t).length := by simp
    obtain ⟨ds,dsCircuit,dsPerm,dsLen,dsW⟩ := splitLegs h₂ k₁ (by simp) (guardPrefix hg)
    obtain ⟨es,esCircuit,esPerm,esLen,esW⟩ := splitLegs h₁ k₂ hs (guardSuffix hg)
    obtain ⟨c,hc,hl⟩ := frontWitness dsW hlen.1
    obtain ⟨e,he,hr⟩ := backWitness esW hlen.2
    refine ⟨ds ++ es, ?_, ?_, ?_, Or.inr ⟨ds,es,c,e,rfl,hc,he,hl,hr⟩⟩
    · intro w hw
      exact (List.mem_append.mp hw).elim (dsCircuit w) (esCircuit w)
    · rw [List.flatten_append]
      refine (dsPerm.append esPerm).trans ?_
      simpa only [List.append_assoc] using List.perm_append_comm_assoc ((a :: t) ++ u) s (d :: v)
    · simp only [List.length_append]; omega
  · refine ⟨[p ++ q], ?_, by simp, ?_, Or.inl rfl⟩
    · intro c hc
      obtain rfl := List.mem_singleton.mp hc
      refine ⟨by simpa using fun h : p = [] ∧ q = [] => hne h.1, ⟨x,chainJoin hp.chain hq.chain⟩, ?_⟩
      rw [List.map_append, List.nodup_append]
      exact ⟨(List.nodup_append.mp hp.simple).1, (List.nodup_append.mp hq.simple).1,
        fun z hz _ hw e => hcol ⟨z,hz,e ▸ hw⟩⟩
    · have := List.length_pos_iff.mpr hne
      simp only [List.length_singleton]; omega
termination_by p.length

/-- Rotate to the chosen occurrence of `a`; the complement is a simple return
chain, possibly empty in the case of a one-arc loop. -/
theorem Circuit.rotateToArc {c : List (Arc V I)} {a : Arc V I} (hc : Circuit c) (ha : a ∈ c) :
    ∃ q : List (Arc V I), (∃ k : ℕ, c.rotate k = a :: q) ∧ (a :: q).Perm c ∧
      Chain a.dst q a.src ∧ (points q a.src).Nodup := by
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem ha
  have hr : (s ++ a :: t).rotate s.length = a :: (t ++ s) := List.rotate_append_length_eq _ _
  have hp := (s ++ a :: t).rotate_perm s.length
  rw [hr] at hp
  obtain ⟨_,⟨v,hc⟩,hs⟩ := hc
  obtain ⟨h₁,h₂⟩ := chainCut hc
  have ht := chainTail h₂
  exact ⟨t ++ s, ⟨s.length,hr⟩, hp, chainJoin ht h₁,
    List.nodup_append_comm.mpr ((hp.map Arc.src).nodup_iff.mpr hs)⟩

/-- For `q` from `y` to `x`, all vertices of its first and last `L` arcs, except
`x` and `y`. Taking from the reversed point list handles short or overlapping ends. -/
noncomputable def protectedEnds (L : ℕ) (q : List (Arc V I)) (x y : V) : Finset V := by
  classical
  let vs := points q x
  exact (((vs.take (L + 1)).toFinset ∪ (vs.reverse.take (L + 1)).toFinset).erase x).erase y

theorem protectedEnds_card (L : ℕ) (q : List (Arc V I)) (x y : V) :
    (protectedEnds L q x y).card ≤ 2 * L + 2 := by
  classical
  let vs := points q x
  let u := vs.take (L+1)
  let t := vs.reverse.take (L+1)
  change (((u.toFinset ∪ t.toFinset).erase x).erase y).card ≤ _
  refine Finset.card_erase_le.trans (Finset.card_erase_le.trans ((Finset.card_union_le _ _).trans ?_))
  have h₁ := u.toFinset_card_le
  have h₂ := t.toFinset_card_le
  have hu : u.length ≤ L+1 := List.length_take_le _ _
  have ht : t.length ≤ L+1 := List.length_take_le _ _
  omega

@[simp] theorem left_notMem_protectedEnds (L : ℕ) (q : List (Arc V I)) (x y : V) :
    x ∉ protectedEnds L q x y := by classical simp [protectedEnds]

@[simp] theorem right_notMem_protectedEnds (L : ℕ) (q : List (Arc V I)) (x y : V) :
    y ∉ protectedEnds L q x y := by classical simp [protectedEnds]

private theorem mem_take_after {α : Type*} {s t : List α} {v : α} {k : ℕ} (h : s.length < k) :
    v ∈ (s ++ v :: t).take k := by
  apply List.mem_take_iff_getElem.mpr
  refine ⟨s.length, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
  rw [List.getElem_append_right (le_refl _)]
  simp

private theorem guard_of_avoid {x y : V} {p q : List (Arc V I)} {L : ℕ}
    (hp : Leg x p y) (hq : Leg y q x)
    (avoid : ∀ w ∈ points p y, w ≠ x → w ≠ y → w ∉ protectedEnds L q x y) : Guard p q L L := by
  classical
  intro s a t he hm
  subst q
  have hqmem : a.src ∈ (s ++ a :: t).map Arc.src := by simp
  have hx : a.src ≠ x := fun e => hq.end_not_src (e ▸ hqmem)
  have hy : a.src ≠ y := fun e => hp.end_not_src (e ▸ hm)
  have hn := avoid a.src (List.mem_append_left _ hm) hx hy
  simp only [protectedEnds, Finset.mem_erase, Finset.mem_union, List.mem_toFinset] at hn
  constructor
  · by_contra! h
    refine hn ⟨hy,hx,Or.inl ?_⟩
    simpa [points, List.append_assoc] using
      (mem_take_after (s := s.map Arc.src) (v := a.src) (t := points t x) (k := L+1)
        (by simp only [List.length_map]; omega))
  · by_contra! h
    refine hn ⟨hy,hx,Or.inr ?_⟩
    simpa [points, List.reverse_append, List.append_assoc] using
      (mem_take_after (s := x :: (t.map Arc.src).reverse) (v := a.src)
        (t := (s.map Arc.src).reverse) (k := L+1)
        (by simp only [List.length_cons, List.length_reverse, List.length_map] at *; omega))

private theorem cap_le_sum {α : Type*} {cs : List (List α)} {c : List α} {L : ℕ}
    (hc : c ∈ cs) (hl : L ≤ c.length) : L ≤ (cs.map fun d => min L d.length).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨c,hc,min_eq_left hl⟩)

private theorem splitPotential {p q : List (Arc V I)} {cs : List (List (Arc V I))} {L : ℕ}
    (hp : p ≠ []) (h : SplitWitness p q L L cs) :
    (if 2 ≤ cs.length then min L (1 + q.length) + L else min L (1 + q.length)) ≤
      (cs.map fun c => min L c.length).sum := by
  rcases h with rfl | ⟨ds,es,d,e,rfl,hd,he,hl,hr⟩
  · have := List.length_pos_iff.mpr hp
    simp only [List.length_singleton, Nat.reduceLeDiff, ↓reduceIte, List.map_singleton,
      List.sum_singleton, List.length_append]
    omega
  · have h₁ := cap_le_sum hd hl
    have h₂ := cap_le_sum he hr
    simp only [List.map_append, List.sum_append]
    split <;> omega

/-- The splitting theorem on the two chains after rotation. The count is at most
`p.length`. In the nonsingleton alternative, two *separate* parts of the output list
contain circuits of length at least `L`. -/
theorem protectedChainSplit {x y : V} {p q : List (Arc V I)} (L : ℕ)
    (hp : Chain x p y) (hq : Chain y q x) (sp : (points p y).Nodup) (sq : (points q x).Nodup)
    (ne : p ≠ []) (avoid : ∀ w ∈ points p y, w ≠ x → w ≠ y → w ∉ protectedEnds L q x y) :
    ∃ cs : List (List (Arc V I)), (∀ c ∈ cs, Circuit c) ∧ cs.flatten.Perm (p ++ q) ∧
      cs.length ≤ p.length ∧
      (cs = [p ++ q] ∨ ∃ ds es d e, cs = ds ++ es ∧ d ∈ ds ∧ e ∈ es ∧ L ≤ d.length ∧ L ≤ e.length) ∧
      (if 2 ≤ cs.length then min L (1 + q.length) + L else min L (1 + q.length)) ≤
        (cs.map fun c => min L c.length).sum := by
  have hr := guard_of_avoid ⟨hp,sp⟩ ⟨hq,sq⟩ avoid
  obtain ⟨cs,hc,he,hn,hw⟩ := splitLegs ⟨hp,sp⟩ ⟨hq,sq⟩ ne hr
  exact ⟨cs,hc,he,hn,hw,splitPotential ne hw⟩

/-- Local substitution for a chosen (in particular, virtual) token. The rotation and
forbidden set are fixed *before* the replacement chain is chosen. -/
theorem Circuit.protectedReplacement {c : List (Arc V I)} {a : Arc V I}
    (hc : Circuit c) (ha : a ∈ c) (L : ℕ) (_hL : 0 < L) :
    ∃ (q : List (Arc V I)) (F : Finset V),
      (∃ k : ℕ, c.rotate k = a :: q) ∧ (a :: q).Perm c ∧ Chain a.dst q a.src ∧
      (points q a.src).Nodup ∧ F.card ≤ 2 * L + 2 ∧ a.src ∉ F ∧ a.dst ∉ F ∧
      ∀ p : List (Arc V I), p ≠ [] → Chain a.src p a.dst → (points p a.dst).Nodup →
        (∀ w ∈ points p a.dst, w ≠ a.src → w ≠ a.dst → w ∉ F) →
        ∃ cs : List (List (Arc V I)), (∀ d ∈ cs, Circuit d) ∧ cs.flatten.Perm (p ++ q) ∧
          cs.length ≤ 1 + p.length ∧
          (if 2 ≤ cs.length then min L (1 + q.length) + L else min L (1 + q.length)) ≤
            (cs.map fun d => min L d.length).sum := by
  obtain ⟨q,hr,hperm,hq,sq⟩ := hc.rotateToArc ha
  refine ⟨q, protectedEnds L q a.src a.dst, hr, hperm, hq, sq, protectedEnds_card ..,
    left_notMem_protectedEnds _ _ _ _, right_notMem_protectedEnds _ _ _ _, ?_⟩
  intro p hne hp sp hav
  obtain ⟨cs,hd,he,hn,_,hpot⟩ := protectedChainSplit L hp hq sp sq hne hav
  exact ⟨cs,hd,he,by omega,hpot⟩

/- Iterated replacement with a stateful routing oracle -/

/-- Interface to the geometric router. `Inv todo used st` can record e.g. per-core
histories, degree and endpoint loads, and freshness of routed edges. The `used` list
contains the actual routed tokens with most recent path first. -/
def ProtectedRouter {S : Type*} (L ℓ : ℕ) (Inv : List (Arc V I) → List (Arc V I) → S → Prop) : Prop :=
  ∀ {a todo used st}, Inv (a :: todo) used st → ∀ F : Finset V,
    F.card ≤ 2 * L + 2 → a.src ∉ F → a.dst ∉ F →
    ∃ (p : List (Arc V I)) (st' : S), p ≠ [] ∧ Chain a.src p a.dst ∧ (points p a.dst).Nodup ∧
      p.length ≤ ℓ ∧ (∀ w ∈ points p a.dst, w ≠ a.src → w ≠ a.dst → w ∉ F) ∧ Inv todo (p ++ used) st'

private abbrev capTotal (L : ℕ) (cs : List (List (Arc V I))) := (cs.map fun d => min L d.length).sum

private theorem capTotal_le (L : ℕ) (cs : List (List (Arc V I))) : capTotal L cs ≤ cs.flatten.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    change min L c.length + capTotal L cs ≤ (c ++ cs.flatten).length
    rw [List.length_append]
    exact Nat.add_le_add (min_le_right ..) ih

private theorem pullCircuit {a : Arc V I} {cs : List (List (Arc V I))} (ha : a ∈ cs.flatten) :
    ∃ c rest, a ∈ c ∧ (c :: rest).Perm cs := by
  obtain ⟨c,hc,hin⟩ := List.mem_flatten.mp ha
  obtain ⟨s,t,rfl,_⟩ := List.eq_append_cons_of_mem hc
  exact ⟨c,s ++ t,hin,List.perm_middle.symm⟩

/-- `k` counts the substitutions which split. Its two uses are dual: each such
substitution costs at most `ℓ` extra circuits and increases potential by at least `L`. -/
private theorem scheduleCore {S : Type*} {L ℓ : ℕ} {Inv : List (Arc V I) → List (Arc V I) → S → Prop}
    (hL : 0 < L) (route : ProtectedRouter L ℓ Inv) {real : List (Arc V I)}
    (todo used : List (Arc V I)) (st : S) (cs : List (List (Arc V I)))
    (hi : Inv todo used st) (hc : ∀ c ∈ cs, Circuit c) (hp : cs.flatten.Perm (todo ++ (used ++ real))) :
    ∃ (out : List (Arc V I)) (st' : S) (ds : List (List (Arc V I))) (k : ℕ),
      Inv [] out st' ∧ (∀ c ∈ ds, Circuit c) ∧ ds.flatten.Perm (out ++ real) ∧
      out.length ≤ used.length + ℓ * todo.length ∧ ds.length ≤ cs.length + ℓ * k ∧
      capTotal L cs + L * k ≤ capTotal L ds := by
  induction todo generalizing used st cs with
  | nil => exact ⟨used,st,cs,0,hi,hc,hp,by simp,by simp,by simp⟩
  | cons a todo ih =>
    obtain ⟨c,rest,ha,hr⟩ := pullCircuit (a := a) (hp.mem_iff.mpr (by simp))
    have hcc := hc c (hr.mem_iff.mp (by simp))
    obtain ⟨q,F,_,hrot,_,_,hF,hx,hy,replace⟩ := hcc.protectedReplacement ha L hL
    obtain ⟨p,st',hne,hchain,hsimple,hshort,hav,hi'⟩ := route hi F hF hx hy
    obtain ⟨parts,hparts,he,hn,hpot⟩ := replace p hne hchain hsimple hav
    let next := parts ++ rest
    have hnext : ∀ d ∈ next, Circuit d := by
      intro d hd
      exact (List.mem_append.mp hd).elim (hparts d) (fun h => hc d (hr.mem_iff.mp (List.mem_cons_of_mem _ h)))
    have hkeep : (q ++ rest.flatten).Perm (todo ++ (used ++ real)) :=
      List.Perm.cons_inv ((hrot.append_right rest.flatten).trans (hr.flatten.trans hp))
    have hperm : next.flatten.Perm (todo ++ ((p ++ used) ++ real)) := by
      rw [show next = parts ++ rest from rfl, List.flatten_append]
      refine (he.append_right rest.flatten).trans ?_
      rw [List.append_assoc]
      refine (hkeep.append_left p).trans ?_
      simpa only [List.append_assoc] using List.perm_append_comm_assoc p todo (used ++ real)
    let k := if 2 ≤ parts.length then 1 else 0
    have hcnt : next.length ≤ cs.length + ℓ * k := by
      have hrlen := hr.length_eq
      simp only [List.length_cons] at hrlen
      simp only [next, List.length_append, k]
      split <;> simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] <;> omega
    have hlocal : min L (1 + q.length) + L * k ≤ capTotal L parts := by
      by_cases hs : 2 ≤ parts.length <;> simpa [k, hs] using hpot
    have hold : capTotal L cs = min L c.length + capTotal L rest :=
      ((hr.map (fun d => min L d.length)).sum_eq).symm
    have hcLen : c.length = 1 + q.length := by simpa [Nat.add_comm] using hrot.length_eq.symm
    have hnextpot : capTotal L cs + L * k ≤ capTotal L next := by
      rw [hold, hcLen]
      have : capTotal L next = capTotal L parts + capTotal L rest := by simp [capTotal, next]
      omega
    obtain ⟨out,st'',ds,k',hi'',hds,hdsperm,hout,hdscnt,hdspot⟩ :=
      ih (p ++ used) st' next hi' hnext hperm
    refine ⟨out,st'',ds,k + k',hi'',hds,hdsperm,?_,?_,?_⟩
    · simp only [List.length_append] at hout
      simp only [List.length_cons, Nat.mul_succ]; omega
    · rw [Nat.mul_add]; omega
    · rw [Nat.mul_add]; omega

/-- Run all links through a stateful oracle. Every final arc token is accounted for
exactly, and `Inv` remains available to the caller for geometric side conditions.
If both initial arc counts (`real.length` and `links.length`) are at most `m`, the
overhead here is at most `ℓ * (1 + ℓ) * m / L`. -/
theorem scheduleProtected {S : Type*} {L ℓ : ℕ} {Inv : List (Arc V I) → List (Arc V I) → S → Prop}
    (hL : 0 < L) (route : ProtectedRouter L ℓ Inv) {real links : List (Arc V I)}
    {st : S} {cs : List (List (Arc V I))} (hi : Inv links [] st) (hc : ∀ c ∈ cs, Circuit c)
    (hp : cs.flatten.Perm (links ++ real)) :
    ∃ (used : List (Arc V I)) (st' : S) (ds : List (List (Arc V I))),
      Inv [] used st' ∧ (∀ c ∈ ds, Circuit c) ∧ ds.flatten.Perm (used ++ real) ∧
      used.length ≤ ℓ * links.length ∧ ds.length ≤ cs.length + ℓ * (real.length + ℓ * links.length) / L := by
  obtain ⟨used,st',ds,k,hi',hds,hperm,hu,hcnt,hpot⟩ :=
    scheduleCore hL route links [] st cs hi hc (real := real) (by simpa using hp)
  simp only [List.length_nil, Nat.zero_add] at hu
  have htotal : ds.flatten.length = used.length + real.length := by simpa only [List.length_append] using hperm.length_eq
  have := capTotal_le L ds
  have hk : k * L ≤ real.length + ℓ * links.length := by rw [Nat.mul_comm]; omega
  have hk' : ℓ * k ≤ ℓ * (real.length + ℓ * links.length) / L := (Nat.le_div_iff_mul_le hL).mpr
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left ℓ hk)
  exact ⟨used,st',ds,hi',hds,hperm,hu,by omega⟩

/-- Uniform `m`-version of the overhead in `scheduleProtected`, with natural division. -/
theorem protectedOverhead_le {L ℓ m r n : ℕ} (hr : r ≤ m) (hn : n ≤ m) :
    ℓ * (r + ℓ * n) / L ≤ ℓ * (1 + ℓ) * m / L := by
  apply Nat.div_le_div_right
  calc
    ℓ * (r + ℓ * n) ≤ ℓ * (m + ℓ * m) := Nat.mul_le_mul_left _ (Nat.add_le_add hr (Nat.mul_le_mul_left _ hn))
    _ = ℓ * (1 + ℓ) * m := by ring

end Erdos184.Local
