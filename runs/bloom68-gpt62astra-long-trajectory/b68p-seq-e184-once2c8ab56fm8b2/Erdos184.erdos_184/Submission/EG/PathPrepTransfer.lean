import Submission.EG.PathPrepWords

/-! # Transferring one endpoint across a new edge

Split every path containing the target `u` into two arms at `u`. A nonempty
arm has a near vertex `w` (adjacent to `u`) and a far vertex `v` (an endpoint
of the path). Reversing this arm exchanges `uw` for `uv` and moves its endpoint
from `v` to `w`. The near vertices of all the arms are distinct.

Starting with the missing edge `ux`, seek a path ending at `x` that avoids
`u`. If this fails, turn an arm ending at `x` and now seek such a path at its
near vertex. Removing the used port gives a decreasing search. In particular
we can turn *both* arms of the same path without any vertex repetition: each
arm keeps exactly its original vertex set. -/

namespace EG.PathPrep

/-- Route the missing near-vertex token `x` to an endpoint in `B`, using each
port at most once. Ports are selected by their distinct near labels. -/
private theorem route (A : Multiset (ℕ × ℕ)) (x : ℕ) (B : Multiset ℕ)
    (hn : (near A).Nodup) (hx : x ∉ near A)
    (hav : ∀ z, z = x ∨ z ∈ near A → z ∈ B ∨ z ∈ far A) :
    ∃ (f : ℕ → Bool) (t : ℕ), t ∈ B ∧ near (A.map (flipPort f)) + {t} = near A + {x} := by
  by_cases hb : x ∈ B
  · exact ⟨fun _ => false, x, hb, by simp [flipPort]⟩
  · obtain ⟨⟨w, v⟩, hp, rfl⟩ := Multiset.mem_map.mp ((hav x (.inl rfl)).resolve_left hb)
    obtain ⟨T, he⟩ := Multiset.exists_cons_of_mem hp
    have hn' : w ∉ near T ∧ (near T).Nodup := by simpa [he, near] using hn
    have not_v : ∀ z, z = w ∨ z ∈ near T → z ≠ v := by
      intro z hz h; apply hx; rw [he]; simpa [near, h] using hz
    have next (z) (hz : z = w ∨ z ∈ near T) : z ∈ B ∨ z ∈ far T := by
      have hm : z ∈ near A := by simpa [he, near] using hz
      rcases hav z (.inr hm) with h | h
      · exact .inl h
      · exact .inr (by simpa [he, far, not_v z hz] using h)
    obtain ⟨f, t, ht, hroute⟩ := route T w B hn'.2 hn'.1 next
    let g := fun z => if z = w then true else f z
    have hmap : T.map (flipPort g) = T.map (flipPort f) := by
      apply Multiset.map_congr rfl
      intro p hp
      have hne : p.1 ≠ w := fun h => hn'.1 (h ▸ Multiset.mem_map_of_mem Prod.fst hp)
      simp [flipPort, g, hne]
    refine ⟨g, t, ht, ?_⟩
    rw [he, Multiset.map_cons, hmap]
    simp only [near, Multiset.map_cons]
    simp only [flipPort, g, if_pos rfl, Prod.swap, ↓reduceIte, ← Multiset.singleton_add]
    calc
      {v} + near (T.map (flipPort f)) + {t} = {v} + (near (T.map (flipPort f)) + {t}) := add_assoc ..
      _ = {w} + near T + {v} := by rw [hroute]; ac_rfl
termination_by A.card
decreasing_by simp [he]

private theorem balance (A : Multiset (ℕ × ℕ)) (f : ℕ → Bool) :
    near (A.map (flipPort f)) + far (A.map (flipPort f)) = near A + far A := by
  induction A using Multiset.induction_on with
  | empty => simp [near, far]
  | cons p A ih =>
    rcases p with ⟨x,y⟩
    simp only [near, far, Multiset.map_cons] at ih ⊢
    cases h : f x <;>
      simp only [← Multiset.singleton_add, flipPort, h,
        Bool.false_eq_true, ↓reduceIte, Prod.swap] at ih ⊢ <;>
      rw [add_add_add_comm, ih] <;> ac_rfl

/-- Split a family into loose paths and pairs of arms. -/
private theorem split_at (u : ℕ) (P : List (List ℕ)) :
    ∃ L D, P.Perm (L ++ joined u D) ∧ ∀ l ∈ L, u ∉ l := by
  induction P with
  | nil => exact ⟨[], [], .nil, by simp⟩
  | cons l P ih =>
    obtain ⟨L,D,hp,hl⟩ := ih
    by_cases hu : u ∈ l
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem hu
      refine ⟨L, (a.reverse,b) :: D, ?_, hl⟩
      simpa [joined, joinAt] using List.perm_cons_append_cons (a ++ u :: b) hp
    · exact ⟨l :: L, D, hp.cons l, by simpa using And.intro hu hl⟩

private theorem eq_cons_of_mem_front {v : ℕ} {l : List ℕ} (h : v ∈ front l) : ∃ r, l = v :: r := by
  cases l with
  | nil => simp [front] at h
  | cons a l => simpa [front] using (show v = a from by simpa [front] using h).symm

private theorem front_snoc {l : List ℕ} (hn : l ≠ []) (u : ℕ) : front (l ++ [u]) = front l := by
  obtain ⟨_,_,rfl⟩ := List.exists_cons_of_ne_nil hn; rfl

private theorem extend_one {W : Finset ℕ} {u t : ℕ} {l : List ℕ} (hw : u ∈ W)
    (h : Valid W l) (hn : u ∉ l) (ht : t ∈ ends l) :
    ∃ q, Valid W q ∧ links q = links l + {edge u t} ∧ ends q + {t} = ends l + {u} := by
  have orient : ∃ r, (l = t :: r ∨ l.reverse = t :: r) := by
    rcases Multiset.mem_add.mp ht with h | h <;>
      obtain ⟨r,hr⟩ := eq_cons_of_mem_front h
    · exact ⟨r,.inl hr⟩
    · exact ⟨r,.inr hr⟩
  obtain ⟨r,hr⟩ := orient
  have perm : l.Perm (t :: r) := by rcases hr with h | h <;> simp [← h]
  have hv := valid_perm perm h
  have hn' : u ∉ t :: r := fun hm => hn (perm.mem_iff.mpr hm)
  have he : links (t :: r) = links l ∧ ends (t :: r) = ends l := by
    rcases hr with h | h <;> simp [← h]
  refine ⟨u :: t :: r, ⟨List.nodup_cons.mpr ⟨hn', hv.1⟩, by simp,
    by rw [List.toFinset_cons]; exact Finset.insert_subset hw hv.2.2⟩, ?_, ?_⟩
  · change {edge u t} + links (t :: r) = _
    rw [he.1, add_comm]
  · rw [← he.2]
    have hnrev : (t :: r).reverse ≠ [] := by simp
    rw [ends, List.reverse_cons, front_snoc hnrev]
    change ({u} + front (t :: r).reverse) + {t} = ({t} + front (t :: r).reverse) + {u}
    ac_rfl

private theorem extend_loose {W : Finset ℕ} {u t : ℕ} {L : List (List ℕ)} (hw : u ∈ W)
    (h : ∀ l ∈ L, Valid W l) (hn : ∀ l ∈ L, u ∉ l) (ht : t ∈ bag ends L) :
    ∃ K, K.length = L.length ∧ (∀ l ∈ K, Valid W l) ∧
      bag links K = bag links L + {edge u t} ∧ bag ends K + {t} = bag ends L + {u} := by
  obtain ⟨l,hl,ht'⟩ := mem_bag.mp ht
  obtain ⟨q,hq,hlink,hend⟩ := extend_one hw (h l hl) (hn l hl) ht'
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hl
  refine ⟨a ++ q :: b, by simp, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons] at h ⊢
    exact ⟨h.1,hq,h.2.2⟩
  · simp only [bag_append, bag_cons, hlink]; ac_rfl
  · simp only [bag_append, bag_cons]
    calc
      _ = (bag ends a + bag ends b) + (ends q + {t}) := by ac_rfl
      _ = _ := by rw [hend]; ac_rfl

theorem on_edge_ends {W : Finset ℕ} {E : Edges} (h : On W E) {a b : ℕ} (he : edge a b ∈ E) :
    a ∈ W ∧ b ∈ W ∧ a ≠ b := by
  have hh := h _ he
  rcases le_total a b with hab | hba
  · simp only [edge, min_eq_left hab, max_eq_right hab] at hh
    exact ⟨hh.1, hh.2.1, hh.2.2.ne⟩
  · simp only [edge, min_eq_right hba, max_eq_left hba] at hh
    exact ⟨hh.2.1, hh.1, hh.2.2.ne'⟩

/-- Add a missing edge `ux` and transfer one endpoint occurrence from `x` to
`u`, keeping the number of paths and all their simplicity constraints. Only
vertices *other than the receiving vertex* need to have an endpoint available. -/
theorem transfer {W : Finset ℕ} {P : List (List ℕ)} {u x : ℕ} (hw : u ∈ W) (hx : x ∈ W)
    (hne : x ≠ u) (hv : ∀ l ∈ P, Valid W l) (hs : (bag links P).Nodup)
    (ho : On W (bag links P).toFinset) (hm : edge u x ∉ bag links P)
    (ha : ∀ v ∈ W, v ≠ u → v ∈ bag ends P) :
    ∃ Q, Q.length = P.length ∧ (∀ l ∈ Q, Valid W l) ∧ bag links Q = bag links P + {edge u x} ∧
      bag ends Q + {x} = bag ends P + {u} := by
  obtain ⟨L,D,hperm,hloose⟩ := split_at u P
  have hL : ∀ l ∈ L, Valid W l := fun l hl => hv l (hperm.mem_iff.mpr (List.mem_append_left _ hl))
  have hD : ∀ l ∈ joined u D, Valid W l := fun l hl => hv l (hperm.mem_iff.mpr (List.mem_append_right _ hl))
  have hl : bag links P = bag links L + inner D + (near (ports D)).map (edge u) := by
    rw [bag_perm links hperm, bag_append, links_joined, add_assoc]
  have he : bag ends P = bag ends L + stubs u D + far (ports D) := by
    rw [bag_perm ends hperm, bag_append, ends_joined, add_assoc]
  have hn := Multiset.Nodup.of_map (edge u) (Multiset.nodup_add.mp (hl ▸ hs)).2.1
  have hedge (w : ℕ) (h : w ∈ near (ports D)) : edge u w ∈ bag links P := by
    rw [hl]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ h))
  have haveEnds (z : ℕ) (hz : z = x ∨ z ∈ near (ports D)) : z ∈ bag ends L ∨ z ∈ far (ports D) := by
    have hh : z ∈ W ∧ z ≠ u := by
      rcases hz with rfl | hz
      · exact ⟨hx,hne⟩
      · have hh := on_edge_ends ho (Multiset.mem_toFinset.mpr (hedge _ hz)); exact ⟨hh.2.1,hh.2.2.symm⟩
    have hmem := ha z hh.1 hh.2
    rw [he, Multiset.mem_add, Multiset.mem_add] at hmem
    exact hmem.elim (fun h => h.elim Or.inl (fun h => (hh.2 (eq_of_mem_stubs h)).elim)) Or.inr
  obtain ⟨f,t,ht,hr⟩ := route (ports D) x (bag ends L) hn (fun h => hm (hedge _ h)) haveEnds
  let A := ports D
  let A' := A.map (flipPort f)
  have hnear : (near A').map (edge u) + {edge u t} = (near A).map (edge u) + {edge u x} := by
    simpa only [Multiset.map_add, Multiset.map_singleton] using congrArg (Multiset.map (edge u)) hr
  have hfar : far A' + {x} = far A + {t} := by
    apply add_left_cancel (a := near A')
    calc
      _ = (near A' + far A') + {x} := by ac_rfl
      _ = far A + (near A + {x}) := by rw [balance A f]; ac_rfl
      _ = _ := by rw [← hr]; ac_rfl
  obtain ⟨K,hk,hKv,hKl,hKe⟩ := extend_loose hw hL hloose ht
  refine ⟨K ++ joined u (turn f D), ?_, ?_, ?_, ?_⟩
  · simp [hperm.length_eq, joined, turn, hk]
  · simpa only [List.forall_mem_append] using And.intro hKv (valid_joined_turn hD f)
  · rw [bag_append, links_joined, inner_turn, ports_turn, hl, hKl]
    calc
      _ = (bag links L + inner D) + ((near A').map (edge u) + {edge u t}) := by ac_rfl
      _ = _ := by rw [hnear]; ac_rfl
  · rw [bag_append, ends_joined, stubs_turn, ports_turn, he]
    calc
      _ = (bag ends K + stubs u D) + (far A' + {x}) := by ac_rfl
      _ = (bag ends K + {t}) + (stubs u D + far A) := by rw [hfar]; ac_rfl
      _ = _ := by rw [hKe]; ac_rfl

end EG.PathPrep
