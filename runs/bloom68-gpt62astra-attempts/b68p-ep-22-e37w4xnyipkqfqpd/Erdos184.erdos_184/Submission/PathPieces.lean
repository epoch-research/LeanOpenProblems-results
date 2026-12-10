import Submission.PathSwitch

/-! # Lists of vertices as switches at a pivot

We keep edge and endpoint *multisets* so that assembling families of paths
is additive. Singleton vertex lists are allowed as temporary paths: they
use no edges and contribute two ends.
-/
namespace EG.PathDecomp

variable {V : Type*}

/-- Edges of consecutive vertices with multiplicities. -/
def trace : List V → Multiset (Sym2 V)
  | [] | [_] => 0
  | x::y::p => {s(x,y)} + trace (y::p)

/-- Both endpoints, even when they coincide. -/
def ends (p : List V) : Multiset V := (p.head?.toList : Multiset V) + (p.getLast?.toList : Multiset V)

theorem ends_of {p : List V} {x y} (ha : p.head? = some x) (hb : p.getLast? = some y) :
    ends p = {x} + {y} := by simp [ends, ha, hb]

theorem trace_cons_of {p : List V} {x : V} (u : V) (h : p.head? = some x) :
    trace (u::p) = {s(u,x)} + trace p := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
  rfl

theorem trace_split (l : List V) (x : V) (r : List V) :
    trace (l ++ x :: r) = trace (l ++ [x]) + trace (x :: r) := by
  induction l with
  | nil => simp [trace]
  | cons y l ih =>
    cases l with
    | nil => simp [trace]
    | cons z l => simpa only [List.cons_append, trace, add_assoc] using
        (congrArg (fun q => ({s(y,z)} : Multiset (Sym2 V)) + q) ih)

@[simp] theorem trace_reverse (l : List V) : trace l.reverse = trace l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change trace (l.reverse ++ y :: [x]) = _
      rw [trace_split]
      rw [← List.reverse_cons]
      change trace (y::l).reverse + ({s(y,x)} + 0) = {s(x,y)} + trace (y::l)
      rw [ih, Sym2.eq_swap (a := y) (b := x), add_zero, add_comm]

theorem trace_card (x : V) (l : List V) : (trace (x::l)).card = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y t ih => simp [trace, ih]

theorem pedges_eq {V : Type*} [DecidableEq V] (l : List V) : pedges l = (trace l).toFinset := by
  induction l with
  | nil => rfl
  | cons x l ih => cases l with
    | nil => rfl
    | cons y t =>
      have hs : pedges (x::y::t) = insert s(x,y) (pedges (y::t)) := by simp [pedges]
      rw [hs, ih]; simp [trace]

structure Valid (S : Finset V) (p : List V) : Prop where
  nonnil : p ≠ []
  nodup : p.Nodup
  verts : ∀ x ∈ p, x ∈ S

theorem Valid.perm {S : Finset V} {p q : List V} (h : Valid S p) (he : q.Perm p) : Valid S q :=
  ⟨fun hz => h.nonnil (by simpa [hz] using he.symm), he.nodup_iff.mpr h.nodup,
    fun x hx => h.verts x (he.mem_iff.mp hx)⟩

theorem Valid.prepend {S : Finset V} {p : List V} {u} (h : Valid S p) (hu : u ∈ S) (ha : u ∉ p) :
    Valid S (u :: p) := ⟨by simp, List.nodup_cons.mpr ⟨ha, h.nodup⟩, by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hu; exact h.verts x hx⟩

/-- A family of paths with the stated edge and endpoint multisets. -/
inductive Pack (S : Finset V) : Multiset (Sym2 V) → Multiset V → Prop
  | nil : Pack S 0 0
  | cons {e t} (p : List V) (hp : Valid S p) (rest : Pack S e t) :
      Pack S (trace p + e) (ends p + t)

theorem Pack.one {S : Finset V} {p : List V} (hp : Valid S p) : Pack S (trace p) (ends p) := by
  simpa using Pack.cons p hp Pack.nil

theorem Pack.add {S : Finset V} {e t e' t'} (h : Pack S e t) (h' : Pack S e' t') :
    Pack S (e+e') (t+t') := by
  induction h with
  | nil => simpa using h'
  | cons p hp _ ih => simpa only [add_assoc] using Pack.cons p hp ih

theorem Pack.mono {S S' : Finset V} {e t} (h : Pack S e t) (hs : S ⊆ S') : Pack S' e t := by
  induction h with
  | nil => exact .nil
  | cons p hp _ ih => exact .cons p ⟨hp.nonnil, hp.nodup, fun x hx => hs (hp.verts x hx)⟩ ih

/-- Edges from `u` to a multiset of ports. -/
def spokes (u : V) (p : Multiset V) := p.map (fun x => s(u,x))
@[simp] theorem spokes_add (u : V) (p q : Multiset V) : spokes u (p+q) = spokes u p + spokes u q :=
  Multiset.map_add ..
@[simp] theorem spokes_zero (u : V) : spokes u 0 = 0 := rfl
@[simp] theorem spokes_one (u x : V) : spokes u {x} = {s(u,x)} := rfl

private def arm (u : V) : List V → Site V
  | [] => .pin u
  | w::ws => .turn w (ws.getLastD w)

private theorem arm_tips (u : V) (l : List V) : (arm u l).tips = {l.getLastD u} := by
  cases l <;> simp only [arm, Site.tips, List.getLastD_cons, List.getLastD_nil]

private theorem arm_ports (u : V) (l : List V) : trace (u::l) = trace l + spokes u (arm u l).ports := by
  cases l with
  | nil => rfl
  | cons w t => exact add_comm ..

/-- The two realizations of a nonempty arm have the same internal edges. -/
private theorem arm_choice (u : V) (l : List V) (p k) (h : (arm u l).Choice p k) :
    ∃ l' : List V, l'.Perm l ∧ k = 0 ∧ trace (u::l') = trace l + spokes u p ∧
      {l'.getLastD u} + p = (arm u l).tips + (arm u l).ports := by
  cases l with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], .refl _, rfl, rfl, rfl⟩
  | cons w ws =>
    let l := w::ws
    have hh : l.head? = some w := rfl
    have ht : l.getLast? = some (ws.getLastD w) := by simp [l, List.getLast?_cons]
    obtain ⟨rfl | rfl, rfl⟩ := h
    · exact ⟨l, .refl _, rfl, arm_ports u l, by simp only [l, List.getLastD_cons, arm, Site.tips, Site.ports]⟩
    · refine ⟨l.reverse, List.reverse_perm _, rfl, ?_, ?_⟩
      · rw [trace_cons_of u (List.head?_reverse.trans ht), trace_reverse, spokes_one, add_comm]
      · simp [List.getLastD_eq_getLast?, List.getLast?_reverse, hh, arm, Site.tips, Site.ports,
          add_comm]

private def joint (u : V) (l r : List V) := l.reverse ++ u :: r

private theorem joint_trace (u : V) (l r : List V) :
    trace (joint u l r) = trace (u::l) + trace (u::r) := by
  rw [joint, trace_split, ← List.reverse_cons, trace_reverse]

private theorem joint_ends (u : V) (l r : List V) :
    ends (joint u l r) = {l.getLastD u} + {r.getLastD u} := by
  apply ends_of
  · simp only [joint, List.head?_append, List.head?_reverse, List.head?_cons, List.getLastD_eq_getLast?]
    cases l.getLast? <;> rfl
  · simp [joint, List.getLast?_cons]

private def Allowed (u : V) (S : Finset V) : Site V → Prop
  | .pin a => a = u
  | .turn w _ => w ∈ S ∧ w ≠ u
  | .free _ _ => True

private theorem arm_allowed (u : V) (l : List V) (S : Finset V) (h : ∀ w ∈ l, w ∈ S ∧ w ≠ u) :
    Allowed u S (arm u l) := by
  cases l with
  | nil => rfl
  | cons w l => exact h _ List.mem_cons_self

/-- Factor a family into sites plus the edges not incident to the pivot. -/
private structure Model (u : V) (S : Finset V) (e : Multiset (Sym2 V)) (t : Multiset V) where
  sites : List (Site V)
  inside : Multiset (Sym2 V)
  allowed : ∀ s ∈ sites, Allowed u S s
  edges_eq : e = inside + spokes u (total Site.ports sites)
  ends_eq : t = total Site.tips sites
  realize : ∀ p k, Layout sites p k → ∃ t',
    Pack S (inside + spokes u p) t' ∧ t' + p = t + total Site.ports sites + Multiset.replicate k u

private theorem model_path {S : Finset V} {u : V} {q : List V} (hu : u ∈ S) (hq : Valid S q) :
    Nonempty (Model u S (trace q) (ends q)) := by
  by_cases hit : u ∈ q
  · obtain ⟨left, r, he⟩ := List.mem_iff_append.mp hit
    let l := left.reverse
    have hj : q = joint u l r := by simp [joint, l, he]
    clear he
    subst q
    have ok : ∀ w ∈ l ++ r, w ∈ S ∧ w ≠ u := by
      intro w hw
      have hm : w ∈ joint u l r := by simpa [joint, List.mem_append] using
        (show w ∈ l ∨ w = u ∨ w ∈ r by grind)
      refine ⟨hq.verts _ hm, ?_⟩
      rintro rfl
      have hn := hq.nodup
      simp [joint, List.nodup_append, List.nodup_cons] at hn
      rcases List.mem_append.mp hw with h | h
      · exact (hn.2.2 _ h).1 rfl
      · exact hn.2.1.1 h
    refine ⟨⟨[arm u l, arm u r], trace l + trace r, ?_, ?_, ?_, ?_⟩⟩
    · intro s hs; rcases (by simpa using hs : s = arm u l ∨ s = arm u r) with rfl | rfl
      · exact arm_allowed _ _ _ fun w hw => ok w (List.mem_append_left _ hw)
      · exact arm_allowed _ _ _ fun w hw => ok w (List.mem_append_right _ hw)
    · rw [joint_trace, arm_ports u l, arm_ports u r]; simp; ac_rfl
    · simp [joint_ends, arm_tips]
    · intro p k hl
      obtain ⟨p₁, i, p₂, j, h₁, h₂, rfl, rfl⟩ := hl
      obtain ⟨l', hlp, rfl, hel, htl⟩ := arm_choice u l p₁ i h₁
      obtain ⟨r', hrp, rfl, her, htr⟩ := arm_choice u r p₂ j (layout_one h₂)
      have hq' := hq.perm (((List.reverse_perm l').trans (hlp.trans (List.reverse_perm l).symm)).append (hrp.cons u) : (joint u l' r').Perm (joint u l r))
      refine ⟨ends (joint u l' r'), ?_, ?_⟩
      · have h : Pack S (trace (joint u l' r')) (ends (joint u l' r')) := Pack.one hq'
        rw [joint_trace, hel, her] at h
        simpa only [spokes_add, add_assoc, add_left_comm, add_comm] using h
      · simp only [joint_ends, total_cons, total_nil, add_zero, Multiset.replicate_zero]
        rw [arm_tips] at htl htr
        calc
          _ = ({l'.getLastD u} + p₁) + ({r'.getLastD u} + p₂) := by ac_rfl
          _ = _ := by rw [htl, htr]; ac_rfl
  · let a := q.head hq.nonnil
    let b := q.getLast hq.nonnil
    have ha : q.head? = some a := List.head?_eq_some_head _
    have hb : q.getLast? = some b := List.getLast?_eq_some_getLast _
    refine ⟨⟨[.free a b], trace q, by simp [Allowed], by simp [Site.ports], ?_, ?_⟩⟩
    · simp [ends_of ha hb, Site.tips]
    · intro p k hl
      rcases layout_one hl with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
      · exact ⟨ends q, by simpa using Pack.one hq, by simp [Site.ports]⟩
      · have hv := hq.prepend hu hit
        have ht : (u::q).getLast? = some b := (List.getLast?_cons_of_ne_nil hq.nonnil).trans hb
        exact ⟨ends (u::q), by simpa [trace_cons_of u ha, add_comm] using Pack.one hv,
          by simp only [ends_of (p := u::q) rfl ht, ends_of ha hb, total_cons, total_nil, Site.ports, add_zero, Multiset.replicate_one]; ac_rfl⟩
      · have hv := (hq.perm (List.reverse_perm q)).prepend hu (by simpa using hit)
        have hh := List.head?_reverse.trans hb
        have ht : (u::q.reverse).getLast? = some a :=
          (List.getLast?_cons_of_ne_nil (by simpa using hq.nonnil)).trans (List.getLast?_reverse.trans ha)
        exact ⟨ends (u::q.reverse), by simpa [trace_cons_of u hh, add_comm] using Pack.one hv,
          by simp only [ends_of (p := u::q.reverse) rfl ht, ends_of ha hb, total_cons, total_nil, Site.ports, add_zero, Multiset.replicate_one]; ac_rfl⟩

private theorem model_add {S : Finset V} {u : V} {e f t s}
    (A : Model u S e t) (B : Model u S f s) : Nonempty (Model u S (e+f) (t+s)) := by
  refine ⟨⟨A.sites ++ B.sites, A.inside + B.inside, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi; exact (List.mem_append.mp hi).elim (A.allowed i) (B.allowed i)
  · refine (congrArg₂ (· + ·) A.edges_eq B.edges_eq).trans ?_
    rw [total_append, spokes_add]; ac_rfl
  · rw [total_append]; exact congrArg₂ (· + ·) A.ends_eq B.ends_eq
  · intro p k h
    obtain ⟨q, i, d, j, hq, hd, rfl, rfl⟩ := layout_append h
    obtain ⟨a, ha, ea⟩ := A.realize q i hq
    obtain ⟨b, hb, eb⟩ := B.realize d j hd
    refine ⟨a+b, ?_, ?_⟩
    · simpa only [spokes_add, add_comm, add_assoc, add_left_comm] using ha.add hb
    · rw [total_append, Multiset.replicate_add]
      calc
        _ = (a+q)+(b+d) := by ac_rfl
        _ = _ := by rw [ea, eb]; ac_rfl

private theorem model_pack {S : Finset V} {u : V} {e t} (hu : u ∈ S) (h : Pack S e t) :
    Nonempty (Model u S e t) := by
  induction h with
  | nil =>
    refine ⟨⟨[], 0, by simp, by simp, rfl, ?_⟩⟩
    rintro p k ⟨rfl, rfl⟩; exact ⟨0, by simpa using (Pack.nil (S := S)), by simp⟩
  | cons p hp _ ih =>
    obtain ⟨A⟩ := model_path hu hp
    obtain ⟨B⟩ := ih
    exact model_add A B

/-- Transfer one endpoint from `v` to `u`, using a new edge `uv`. The
cover hypothesis allows one missing endpoint, at `r`. -/
theorem transfer [DecidableEq V] {S : Finset V} {u v r : V} {e t}
    (h : Pack S e t) (hu : u ∈ S) (hv : v ∈ S) (hn : v ≠ u)
    (hedges : (e + {s(u,v)}).Nodup) (hcover : S.val + {v} ≤ t + {r}) :
    ∃ t', Pack S (e + {s(u,v)}) t' ∧ t' + {v} = t + {u} := by
  obtain ⟨M⟩ := model_pack hu h
  let ps := total Site.ports M.sites
  have hm : (spokes u (ps + {v})).Nodup := by
    rw [M.edges_eq, add_assoc] at hedges
    simpa only [spokes_add, spokes_one, ps] using (Multiset.nodup_add.mp hedges).2.1
  have hl := augment M.sites S u v r hv hn (fun w z hs => M.allowed (.turn w z) hs)
    (fun a hs => M.allowed (.pin a) hs) (Multiset.Nodup.of_map _ hm) (M.ends_eq ▸ hcover)
  obtain ⟨t', ht, he⟩ := M.realize _ _ hl
  refine ⟨t', ?_, ?_⟩
  · simpa only [M.edges_eq, spokes_add, spokes_one, add_assoc] using ht
  · apply add_right_cancel (b := ps)
    simpa only [ps, Multiset.replicate_one, add_comm, add_assoc, add_left_comm] using he

end EG.PathDecomp
