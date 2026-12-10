import Submission.Basic184

/-! # Inserting an edge by path-prefix exchanges

Paths here are oriented just to distinguish one of their ends. We allow a
singleton vertex as a path with a distinguished start but no edges. We keep
multisets of starts and of edges, so an exchange tracks multiplicities.
-/

namespace EG184.PathPartition

variable {V : Type*}

/-- A nonempty vertex list, with its start accessible without any side condition. -/
abbrev Route (V : Type*) := V × List V

def vertices (p : Route V) : List V := p.1 :: p.2

def segments (p : List V) : Multiset (Sym2 V) := ↑(lineEdges p)

def edges (D : Multiset (Route V)) : Multiset (Sym2 V) := D.bind (fun p => segments (vertices p))

def starts (D : Multiset (Route V)) : Multiset V := D.map Prod.fst

def Good (U : Finset V) (D : Multiset (Route V)) : Prop :=
  ∀ p ∈ D, (vertices p).Nodup ∧ ∀ v ∈ vertices p, v ∈ U

@[simp] theorem vertices_pair (y : V) (p : List V) : vertices (y, p) = y :: p := rfl

@[simp] theorem segments_singleton (x : V) : segments [x] = 0 := rfl

@[simp] theorem segments_cons (x y : V) (t : List V) :
    segments (x :: y :: t) = {s(x,y)} + segments (y :: t) := rfl

@[simp] theorem edges_cons (p : Route V) (D : Multiset (Route V)) :
    edges (p ::ₘ D) = segments (vertices p) + edges D := Multiset.cons_bind ..

@[simp] theorem starts_cons (p : Route V) (D : Multiset (Route V)) :
    starts (p ::ₘ D) = {p.1} + starts D := Multiset.map_cons ..

@[simp] theorem good_cons (p : Route V) (D : Multiset (Route V)) (U : Finset V) :
    Good U (p ::ₘ D) ↔ ((vertices p).Nodup ∧ ∀ v ∈ vertices p, v ∈ U) ∧ Good U D := by
  simp [Good]

private theorem segments_cut (a : List V) (x : V) (t : List V) :
    segments (a ++ x :: t) = segments (a ++ [x]) + segments (x :: t) := by
  induction a with
  | nil => simp
  | cons y a ih =>
    cases a with
    | nil => simp
    | cons z a => simpa [add_assoc] using ih

private theorem segments_reverse (p : List V) : segments p.reverse = segments p := by
  induction p using List.twoStepInduction with
  | nil => rfl
  | singleton x => rfl
  | cons_cons x y t _ ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [segments_cut, segments_cons, segments_singleton, add_zero]
    rw [show segments (t.reverse ++ [y]) = segments (y :: t) from by simpa only [List.reverse_cons] using ih y, segments_cons]
    rw [Sym2.eq_swap (a := y) (b := x), add_comm]

/-- Rotate the part before `x`. The chord `xy` enters, and one edge `xz`
leaves; its other endpoint `z` becomes the new start. -/
private theorem rotate {x y : V} {t : List V} (ht : x ∈ t)
    (hn : (y :: t).Nodup) (hnew : s(x,y) ∉ segments (y :: t)) :
    ∃ (z : V) (b : List V), (z :: b).Perm (y :: t) ∧ x ≠ z ∧
      s(x,z) ∈ segments (y :: t) ∧
      segments (z :: b) + {s(x,z)} = segments (y :: t) + {s(x,y)} := by
  obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp ht
  rcases List.eq_nil_or_concat' a with rfl | ⟨l, z, rfl⟩
  · exact False.elim (hnew (by simp [Sym2.eq_swap]))
  simp only [List.append_assoc, List.singleton_append] at hn hnew ⊢
  let p := (y :: l) ++ [z]
  have hp : p.reverse = z :: (l.reverse ++ [y]) := by simp [p]
  have hperm : (z :: (l.reverse ++ y :: x :: b)).Perm (y :: (l ++ z :: x :: b)) := by
    simpa [hp, p] using (List.reverse_perm p).append_right (x :: b)
  have hne : x ≠ z := by
    have ht' : (z :: x :: b).Nodup := (List.nodup_cons.mp hn).2.of_append_right
    exact fun h => (List.nodup_cons.mp ht').1 (List.mem_cons.mpr (.inl h.symm))
  have ho : segments (y :: (l ++ z :: x :: b)) =
      segments p + ({s(x,z)} + segments (x :: b)) := by
    simpa [p, Sym2.eq_swap] using segments_cut (y :: l) z (x :: b)
  have hr : segments (z :: (l.reverse ++ y :: x :: b)) =
      segments p + ({s(x,y)} + segments (x :: b)) := by
    have he : segments ((z :: l.reverse) ++ [y]) = segments p := by
      simpa only [hp, List.cons_append] using segments_reverse p
    change segments (z :: (l.reverse ++ [y])) = segments p at he
    simpa only [List.cons_append, he, segments_cons, Sym2.eq_swap] using
      segments_cut (z :: l.reverse) y (x :: b)
  refine ⟨z, _, hperm, hne, by rw [ho]; simp, ?_⟩
  rw [ho, hr]; ac_rfl

/-- Add a missing edge `xy`, shifting a distinguished start from `y` to `x`.
When the path chosen at `y` already hits `x`, rotate it and recursively
insert the displaced edge in the *other* paths. The recursive call still
has a start available for each neighbor of `x`: the start discarded on
passing to the other paths was `y`, not an old neighbor of `x`. -/
theorem exchange (U : Finset V) (D : Multiset (Route V)) (x y : V)
    (hgood : Good U D) (hnd : (edges D).Nodup) (hnew : s(x,y) ∉ edges D)
    (hxy : x ≠ y) (hx : x ∈ U) (hy : y ∈ starts D)
    (hav : ∀ v, s(x,v) ∈ edges D → v ∈ starts D) :
    ∃ D', Good U D' ∧ edges D' = edges D + {s(x,y)} ∧
      starts D' + {y} = starts D + {x} := by
  classical
  obtain ⟨⟨a,t⟩, hp, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨d, rfl⟩ := Multiset.exists_cons_of_mem hp
  obtain ⟨⟨hn, hs⟩, hg⟩ := (good_cons ..).mp hgood
  simp only [vertices_pair] at hn hs
  simp only [edges_cons, starts_cons, vertices_pair] at hnd hnew hav ⊢
  obtain ⟨_, hd, dis⟩ := Multiset.nodup_add.mp hnd
  by_cases ht : x ∈ t
  · obtain ⟨z, b, perm, hxz, hz, he⟩ := rotate ht hn (fun h => hnew (Multiset.mem_add.mpr (.inl h)))
    have avail : ∀ v, s(x,v) ∈ segments (a :: t) + edges d → v ∈ starts d := by
      intro v hv
      have hva : v ≠ a := fun e => hnew (e ▸ hv)
      simpa [hva] using hav v hv
    obtain ⟨d', gd', ed', sd'⟩ := exchange U d x z hg hd
      (Multiset.disjoint_left.mp dis hz) hxz hx (avail z (Multiset.mem_add.mpr (.inl hz)))
      (fun v h => avail v (Multiset.mem_add.mpr (.inr h)))
    refine ⟨(z,b) ::ₘ d', (good_cons ..).mpr ⟨⟨perm.nodup_iff.mpr hn,
      fun v h => hs v (perm.mem_iff.mp h)⟩, gd'⟩, ?_, ?_⟩
    · simp only [edges_cons, vertices_pair, ed']
      calc _ = (segments (z :: b) + {s(x,z)}) + edges d := by ac_rfl
           _ = _ := by rw [he]; ac_rfl
    · simp only [starts_cons]
      calc _ = (starts d' + {z}) + {a} := by ac_rfl
           _ = _ := by rw [sd']; ac_rfl
  · refine ⟨(x, a :: t) ::ₘ d, (good_cons ..).mpr ⟨⟨?_, ?_⟩, hg⟩, ?_, ?_⟩
    · exact List.nodup_cons.mpr ⟨by simp [hxy, ht], hn⟩
    · intro v hv; exact (List.mem_cons.mp hv).elim (fun e => e ▸ hx) (hs v)
    · simp only [edges_cons, vertices_pair, segments_cons]; ac_rfl
    · simp only [starts_cons]; ac_rfl
termination_by D.card
decreasing_by simp_all

end EG184.PathPartition
