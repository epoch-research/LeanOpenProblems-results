import Submission.CompressDefs

/-! Lift one cyclic vertex list. At a compressed vertex the incoming and outgoing
edge representatives contribute **one block**: a real arc, optionally preceded by
one virtual arc. All sources within the block project to that vertex. -/

namespace Erdos184.Local
open Finset
variable {V I : Type*}

/-- Lists, not sets: parallel marked arcs are kept with their multiplicities. -/
def realTokens (c : List (Arc V I)) := c.filter (fun a => a.mark.isNone)
def linkTokens (c : List (Arc V I)) := c.filter (fun a => a.mark.isSome)

/-- A link belongs to a single compressed fiber and carries its bank as its mark. -/
def OwnedLink (W : I → Finset V) (f : V → V) (a : Arc V I) : Prop :=
  ∃ i, a.mark = some i ∧ a.src ≠ a.dst ∧ a.src ∈ W i ∧ a.dst ∈ W i ∧ f a.src = f a.dst

/-- Only the ownership of unequal pairs in a fiber is needed. -/
def CommonOwner (S : Finset V) (W : I → Finset V) (f : V → V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y → x ≠ y → ∃ i, x ∈ W i ∧ y ∈ W i

namespace Pull

/-- Orient a preimage according to a prescribed traversal of its image. -/
private theorem orient [DecidableEq V] {E : Edges V} {f : V → V} {u v : V}
    (h : s(u,v) ∈ E.image (Sym2.map f)) :
    ∃ a : Arc V I, a.mark = none ∧ a.edge ∈ E ∧ f a.src = u ∧ f a.dst = v := by
  obtain ⟨e, he, eq⟩ := mem_image.mp h
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.eq_iff.mp eq with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨⟨x,y,none⟩, rfl, he, hx, hy⟩
    · exact ⟨⟨y,x,none⟩, rfl, show s(y,x) ∈ E by rwa [Sym2.eq_swap (a := y)], hx, hy⟩

private theorem orientZip [DecidableEq V] {E : Edges V} {f : V → V} (us vs : List V)
    (hlen : us.length = vs.length)
    (hs : ∀ e ∈ us.zipWith (fun x y => s(x,y)) vs, e ∈ E.image (Sym2.map f)) :
    ∃ rs : List (Arc V I), rs.map (fun a => f a.src) = us ∧ rs.map (fun a => f a.dst) = vs ∧
      ∀ a ∈ rs, a.mark = none ∧ a.edge ∈ E := by
  induction us generalizing vs with
  | nil => obtain rfl : vs = [] := by simpa using hlen.symm
           exact ⟨[], rfl, rfl, by simp⟩
  | cons u us ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      obtain ⟨a,hr,he,hx,hy⟩ := orient (I := I) (hs s(u,v) (by simp))
      obtain ⟨rs,hxs,hys,hr'⟩ := ih vs (by simpa using hlen) (fun e h => hs _ (by simp [h]))
      exact ⟨a :: rs, by simp [hx,hxs], by simp [hy,hys], fun b hb =>
        (List.mem_cons.mp hb).elim (fun eq => eq ▸ And.intro hr he) (hr' b)⟩

private theorem zip_proj (f : V → V) (rs : List (Arc V I)) :
    (rs.map (fun a => f a.src)).zipWith (fun x y => s(x,y)) (rs.map (fun a => f a.dst)) =
      rs.map (fun a => a.edge.map f) := by
  induction rs with
  | nil => rfl
  | cons a rs ih => simp [ih]

/-- Splice a list of real arcs. `ins` is the list of incoming endpoints at its
vertices, so `ins ++ [z] = x :: rs.map Arc.dst`. Each virtual source is charged to
one entry of `ins`, each virtual destination to one entry of `rs.map Arc.src`. -/
private theorem sew {S : Finset V} {f : V → V} {W : I → Finset V}
    (owner : CommonOwner S W f) (rs : List (Arc V I)) (ins : List V) (x z : V)
    (hshift : ins ++ [z] = x :: rs.map Arc.dst)
    (halign : ins.map f = rs.map (fun a => f a.src))
    (hsimple : (rs.map (fun a => f a.src)).Nodup)
    (hins : ∀ v ∈ ins, v ∈ S) (hreal : ∀ a ∈ rs, a.mark = none ∧ a.src ∈ S) :
    ∃ c : List (Arc V I), Chain x c z ∧ (c.map Arc.src).Nodup ∧
      (∀ v ∈ c.map Arc.src, f v ∈ rs.map (fun a => f a.src)) ∧ realTokens c = rs ∧
      (∀ a ∈ linkTokens c, OwnedLink W f a) ∧
      ((linkTokens c).map Arc.src : Multiset V) ≤ ins ∧
      ((linkTokens c).map Arc.dst : Multiset V) ≤ rs.map Arc.src := by
  induction rs generalizing ins x z with
  | nil =>
    obtain rfl : ins = [] := by simpa using halign
    obtain rfl : x = z := by simpa using hshift.symm
    exact ⟨[], .nil _, by simp, by simp, rfl, by simp [linkTokens], le_rfl, le_rfl⟩
  | cons a rs ih =>
    cases ins with
    | nil => simp at halign
    | cons u ins =>
      obtain ⟨rfl, shift⟩ := List.cons.inj hshift
      obtain ⟨hfx, align⟩ := List.cons.inj halign
      obtain ⟨hnew,htail⟩ := List.nodup_cons.mp hsimple
      obtain ⟨c,hc,hn,hin,hr,hv,hs,hd⟩ := ih ins a.dst z shift align htail
        (fun v h => hins v (.tail _ h)) (fun b h => hreal b (.tail _ h))
      obtain ⟨ma,hsa⟩ := hreal a (.head _)
      have na : a.src ∉ c.map Arc.src := fun h => hnew (hin _ h)
      have nu : u ∉ c.map Arc.src := fun h => hnew (hfx ▸ hin _ h)
      have hsrc : ∀ w ∈ (a :: c).map Arc.src, f w ∈ (a :: rs).map (fun b => f b.src) := by
        intro w hw
        exact (List.mem_cons.mp hw).elim (fun eq => eq ▸ .head _) (fun h => .tail _ (hin _ h))
      by_cases eq : u = a.src
      · subst u
        exact ⟨a :: c, .cons a rfl hc, List.nodup_cons.mpr ⟨na,hn⟩, hsrc,
          by simpa [realTokens, ma] using congrArg (a :: ·) hr,
          by simpa [linkTokens, ma] using hv,
          by simpa [linkTokens, ma] using hs.trans (Multiset.le_cons_self _ a.src),
          by simpa [linkTokens, ma] using hd.trans (Multiset.le_cons_self _ a.src)⟩
      · obtain ⟨i,hui,hai⟩ := owner u (hins _ (.head _)) a.src hsa hfx eq
        let k : Arc V I := ⟨u,a.src,some i⟩
        have hk : OwnedLink W f k := ⟨i,rfl,eq,hui,hai,hfx⟩
        refine ⟨k :: a :: c, .cons k rfl (.cons a rfl hc), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [k,eq,nu,na,hn]
        · intro w hw
          exact (List.mem_cons.mp hw).elim (fun e => by simp [e,k,hfx]) (hsrc w)
        · simpa [realTokens,k,ma] using congrArg (a :: ·) hr
        · intro b hb
          have hb' : b = k ∨ b ∈ linkTokens c := by simpa [linkTokens,k,ma] using hb
          exact hb'.elim (fun e => e ▸ hk) (hv b)
        · simpa [linkTokens,k,ma] using Multiset.cons_le_cons u hs
        · simpa [linkTokens,k,ma] using Multiset.cons_le_cons a.src hd

/-- A compressed cycle lifts without rotation of its real-edge list.  Besides
simplicity and projection, record the stronger two oriented incidence bounds. -/
theorem liftCycle [DecidableEq V] {E : Edges V} {S : Finset V} {W : I → Finset V} {f : V → V}
    (supp : Supported E S) (owner : CommonOwner S W f) {vs : List V} (hne : vs ≠ [])
    (hvs : vs.Nodup) (he : ∀ e ∈ cycEdges vs, e ∈ E.image (Sym2.map f)) :
    ∃ c : List (Arc V I), Circuit c ∧
      (realTokens c).map (fun a => a.edge.map f) = cycEdges vs ∧
      (∀ a ∈ realTokens c, a.edge ∈ E) ∧ (∀ a ∈ linkTokens c, OwnedLink W f a) ∧
      ((linkTokens c).map Arc.src : Multiset V) ≤ (realTokens c).map Arc.dst ∧
      ((linkTokens c).map Arc.dst : Multiset V) ≤ (realTokens c).map Arc.src := by
  cases vs with
  | nil => contradiction
  | cons v vs =>
    obtain ⟨rs,hx,hy,hr⟩ := orientZip (I := I) (v::vs) ((v::vs).rotate 1) (by simp) he
    have hm : rs.map (fun a => a.edge.map f) = cycEdges (v::vs) := by
      rw [← zip_proj, hx, hy, cycEdges]
    have hne' : rs ≠ [] := by intro h; simp [h] at hx
    obtain ⟨bs,a,rfl⟩ : ∃ bs a, rs = bs ++ [a] :=
      ⟨rs.dropLast, rs.getLast hne', (List.dropLast_concat_getLast hne').symm⟩
    have endeq : bs.map (fun b => f b.dst) ++ [f a.dst] = vs ++ [v] := by simpa using hy
    have pre := List.append_inj_left' endeq rfl
    have last : f a.dst = v := by simpa using List.append_inj_right' endeq rfl
    let ins := a.dst :: bs.map Arc.dst
    have hi : ∀ u ∈ ins, u ∈ S := by
      intro u hu
      rcases List.mem_cons.mp hu with h | h
      · exact h ▸ (supp _ _ (hr a (by simp)).2).2
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        exact (supp _ _ (hr b (by simp [hb])).2).2
    obtain ⟨c,hc,hn,_,real,links,cs,cd⟩ := sew owner (bs ++ [a]) ins a.dst a.dst
      (by simp [ins]) (by simpa [ins, List.map_map, Function.comp_def, pre, last] using hx.symm)
      (hx ▸ hvs) hi (fun b hb => ⟨(hr b hb).1, (supp _ _ (hr b hb).2).1⟩)
    have cn : c ≠ [] := fun h => by simp [h, realTokens] at real
    refine ⟨c, ⟨cn, ⟨_,hc⟩, hn⟩, real ▸ hm, ?_, links, ?_, real ▸ cd⟩
    · exact fun b hb => (hr b (real ▸ hb)).2
    · simpa [real,ins,← Multiset.coe_add,add_comm] using cs

end Pull
end Erdos184.Local
