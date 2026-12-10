import Submission.EG.PathPartitionBase

/-! The single-edge rotation lemma. At a fixed pivot the arms have distinct
near ends, since the old edges have no multiplicity. Starting with a missing
spoke, chase terminals through arms until reaching a path which avoids the
pivot. Flip the traversed arms and extend that last path. Even when both arms
of one path are traversed, they can be flipped independently: their vertex
sets do not change. -/

namespace EG.PathPacking

theorem arm_search (A : Multiset Arc) (L : Multiset ℕ) (v : ℕ)
    (hn : (A.map Prod.fst).Nodup) (hm : v ∉ A.map Prod.fst)
    (ht : ∀ z, z = v ∨ z ∈ A.map Prod.fst → z ∈ L + A.map Prod.snd) :
    ∃ (S : Finset ℕ) (w : ℕ), w ∈ L ∧
      A.map (near S) + {w} = A.map Prod.fst + {v} ∧
      A.map (far S) + {v} = A.map Prod.snd + {w} := by
  by_cases hv : v ∈ L
  · exact ⟨∅, v, hv, by simp, by simp⟩
  obtain ⟨⟨z,t⟩, hzt, rfl⟩ := Multiset.mem_map.mp
    ((Multiset.mem_add.mp (ht v (Or.inl rfl))).resolve_left hv)
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hzt
  simp only [Multiset.map_cons, Multiset.nodup_cons] at hn
  simp only [Multiset.map_cons, Multiset.mem_cons, not_or] at hm
  have hlt : R.card < ((z,t) ::ₘ R).card := by simp
  obtain ⟨S,w,hw,h₁,h₂⟩ := arm_search R L z hn.2 hn.1 (by
    intro x hx
    have hx' : x ∈ (((z,t) ::ₘ R).map Prod.fst) := by simpa using hx
    have hxt : x ≠ t := fun e => by subst x; exact hx.elim hm.1 hm.2
    simpa [Multiset.mem_add, hxt] using ht x (Or.inr hx'))
  have hne {p : Arc} (hp : p ∈ R) : p.1 ≠ z := fun e => hn.1 (Multiset.mem_map.mpr ⟨p,hp,e⟩)
  have hm₁ : R.map (near (insert z S)) = R.map (near S) :=
    Multiset.map_congr rfl fun p hp => by simp [near, hne hp]
  have hm₂ : R.map (far (insert z S)) = R.map (far S) :=
    Multiset.map_congr rfl fun p hp => by simp [far, hne hp]
  have ez : near (insert z S) (z,t) = t := by simp [near]
  have et : far (insert z S) (z,t) = z := by simp [far]
  refine ⟨insert z S, w, hw, ?_, ?_⟩
  · simp only [Multiset.map_cons, hm₁, ez]
    simp only [← Multiset.singleton_add]
    rw [add_assoc, h₁]; ac_rfl
  · simp only [Multiset.map_cons, hm₂, et]
    simp only [← Multiset.singleton_add]
    calc
      _ = (R.map (far S) + {z}) + {t} := by ac_rfl
      _ = _ := by rw [h₂]; ac_rfl
termination_by A.card

theorem orient {p : List ℕ} {w : ℕ} (hw : w ∈ tips p) :
    ∃ q, p.Perm q ∧ q.headD 0 = w ∧ links q = links p ∧ tips q = tips p := by
  rcases (show w = p.headD 0 ∨ w = p.getLastD 0 by simpa [tips] using hw) with h | h
  · exact ⟨p, List.Perm.refl _, h.symm, rfl, rfl⟩
  · exact ⟨p.reverse, p.reverse_perm.symm, by simp [h], links_reverse _, tips_reverse _⟩

theorem extend_free {V : Vs} {F : Bag} {u w : ℕ} (hu : u ∈ V) (hg : Valid V F)
    (hf : ∀ p ∈ F, u ∉ p) (hw : w ∈ ends F) :
    ∃ F', Valid V F' ∧ edges F' = {s(u,w)} + edges F ∧ ends F' + {w} = ends F + {u} := by
  obtain ⟨p,hp,hw⟩ := Multiset.mem_bind.mp hw
  obtain ⟨q, hpq, hqw, hqe, hqt⟩ := orient hw
  have hq := (hg p hp).perm hpq
  have huq : u ∉ q := fun h => hf p hp (hpq.mem_iff.mpr h)
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hp
  refine ⟨(u::q) ::ₘ R, ?_, ?_, ?_⟩
  · intro l hl
    rcases Multiset.mem_cons.mp hl with rfl | h
    · exact ⟨by simp, List.nodup_cons.mpr ⟨huq, hq.2.1⟩, by simpa [hu] using hq.2.2⟩
    · exact hg _ (Multiset.mem_cons_of_mem h)
  · simp only [edges, Multiset.cons_bind, links_prepend _ hq.1, hqw, hqe, add_assoc]
  · have hh := tips_prepend u hq.1
    rw [hqw,hqt] at hh
    simp only [ends, Multiset.cons_bind]
    calc
      _ = (tips (u::q) + {w}) + R.bind tips := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl

theorem edges_add (F R : Bag) : edges (F+R) = edges F + edges R := Multiset.add_bind ..

theorem ends_add (F R : Bag) : ends (F+R) = ends F + ends R := Multiset.add_bind ..

/-- Insert `uv`, moving one terminal from `v` to `u`. We only need terminals
at `v` and the current neighbors of `u`. -/
theorem transfer {V : Vs} {D : Bag} {u v : ℕ} (hu : u ∈ V) (hg : Valid V D)
    (he : (edges D).Nodup) (hmiss : s(u,v) ∉ edges D)
    (ht : ∀ z, z = v ∨ s(u,z) ∈ edges D → z ≠ u ∧ z ∈ ends D) :
    ∃ D', Valid V D' ∧ edges D' = {s(u,v)} + edges D ∧ ends D' + {v} = ends D + {u} := by
  obtain ⟨F,R,hD,hF⟩ := split_bag u D
  let A := arms R
  let spoke := fun z => s(u,z)
  have he0 : edges D = edges F + (core R + (A.map Prod.fst).map spoke) := by
    rw [hD, edges_add]; simp only [A, spoke, ← rot_empty u, edges_rot, near_empty]
  have ht0 : ends D = ends F + (stubs u R + A.map Prod.snd) := by
    rw [hD, ends_add]; simp only [A, ← rot_empty u, ends_rot, far_empty]
  have hsp (z : ℕ) (hz : z ∈ A.map Prod.fst) : s(u,z) ∈ edges D := by
    rw [he0]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))))
  have hn : (A.map Prod.fst).Nodup := by
    rw [he0] at he
    exact Multiset.Nodup.of_map spoke ((Multiset.nodup_add.mp (Multiset.nodup_add.mp he).2.1).2.1)
  obtain ⟨S,w,hw,hnear,hfar⟩ := arm_search A (ends F) v hn (fun h => hmiss (hsp _ h)) (by
    intro z hz
    obtain ⟨hzu,hzt⟩ := ht z (hz.imp_right (hsp _))
    rw [ht0] at hzt
    simp only [Multiset.mem_add] at hzt ⊢
    rcases hzt with h | h | h
    · exact .inl h
    · exact False.elim (hzu (mem_stubs h))
    · exact .inr h)
  obtain ⟨F',hg',he',ht'⟩ := extend_free hu (fun p hp => hg p (hD ▸ Multiset.mem_add.mpr (.inl hp))) hF hw
  refine ⟨F' + R.map (rot u S), ?_, ?_, ?_⟩
  · intro l hl
    rcases Multiset.mem_add.mp hl with h | h
    · exact hg' l h
    · obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp h
      exact (hg _ (hD ▸ Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)))).perm
        (rot_perm u S f)
  · have hh := congrArg (Multiset.map spoke) hnear
    simp only [Multiset.map_add, Multiset.map_singleton] at hh
    rw [edges_add, he0, he', edges_rot]
    change ({spoke w} + edges F) + (core R + (A.map (near S)).map spoke) = _
    calc
      _ = (edges F + core R) + ((A.map (near S)).map spoke + {spoke w}) := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl
  · rw [ends_add, ht0, ends_rot]
    apply add_right_cancel (b := ({w} : Multiset ℕ))
    calc
      _ = (ends F' + {w}) + (stubs u R + (A.map (far S) + {v})) := by ac_rfl
      _ = _ := by rw [ht',hfar]; ac_rfl

end EG.PathPacking
