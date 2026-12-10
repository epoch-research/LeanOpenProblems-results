import Submission.EGPathCore
/-! # Endpoint transfer by reversing arms of paths meeting a fixed anchor -/
namespace EG.PathPack
variable {V : Type*} [DecidableEq V]

/-- If every relevant label has an available tip, follow distinct root labels to an unanchored tip.
We record the arms to flip by their (distinct) old roots. -/
theorem flips (M : Multiset (V × V)) (ok : V → Prop) (v : V)
    (hn : (M.map Prod.fst).Nodup) (hv : v ∉ M.map Prod.fst)
    (ha : ∀ z ∈ v ::ₘ M.map Prod.fst, ok z ∨ z ∈ M.map Prod.snd) :
    ∃ (S : Finset V) (t : V), ok t ∧ (∀ z ∈ S, z ∈ M.map Prod.fst) ∧
      ((M.map (swapAt S)).map Prod.fst) + {t} = M.map Prod.fst + {v} ∧
      ((M.map (swapAt S)).map Prod.snd) + {v} = M.map Prod.snd + {t} := by
  classical
  by_cases h : ok v
  · exact ⟨∅,v,h,by simp,by simp [swapAt],by simp [swapAt]⟩
  have ht := (ha v (by simp)).resolve_left h
  obtain ⟨⟨w,z⟩,hslot,e⟩ := Multiset.mem_map.mp ht
  change z = v at e
  subst z
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hslot
  simp only [Multiset.map_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hn hv
  have ha' : ∀ z ∈ w ::ₘ m.map Prod.fst, ok z ∨ z ∈ m.map Prod.snd := by
    intro z hz
    have hz' : z ≠ v := fun ez => (Multiset.mem_cons.mp hz).elim
      (fun e => hv.1 (ez.symm.trans e)) (fun e => hv.2 (ez ▸ e))
    have hh := ha z (by simpa only [Multiset.map_cons] using Multiset.mem_cons_of_mem hz)
    simpa only [Multiset.map_cons, Multiset.mem_cons, hz', false_or] using hh
  obtain ⟨S,t,ht,hS,hf,hs⟩ := flips m ok w hn.2 hn.1 ha'
  have hkeep : m.map (swapAt (insert w S)) = m.map (swapAt S) := by
    apply Multiset.map_congr rfl
    intro p hp
    have hw : p.1 ≠ w := fun e => hn.1 (Multiset.mem_map.mpr ⟨p,hp,e⟩)
    simp [swapAt, hw]
  have hflip : swapAt (insert w S) (w,v) = (v,w) := by simp [swapAt]
  refine ⟨insert w S, t, ht, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · simp
    · simp [hS z hz]
  · simp only [Multiset.map_cons, hkeep, hflip]
    simp only [← Multiset.singleton_add]
    simpa only [add_comm, add_left_comm, add_assoc] using congrArg ({v} + ·) hf
  · simp only [Multiset.map_cons, hkeep, hflip]
    simp only [← Multiset.singleton_add]
    simpa only [add_comm, add_left_comm, add_assoc] using congrArg ({v} + ·) hs
termination_by M.card

omit [DecidableEq V] in
theorem extend_free_path {u t : V} {p : List V} (hn : p.Nodup) (hu : u ∉ p) (ht : t ∈ ends p) :
    ∃ q : List V, q.Nodup ∧ edges q = edges p + {s(u,t)} ∧ ends q + {t} = ends p + {u} := by
  have reorient (l : List V) (hl : t ∈ first l) : ∃ a, l = t::a := by
    cases l with
    | nil => simp at hl
    | cons x l => simp_all
  have step (l : List V) (hn : l.Nodup) (hu : u ∉ l) (ht : t ∈ first l) :
      ∃ q : List V, q.Nodup ∧ edges q = edges l + {s(u,t)} ∧ ends q + {t} = ends l + {u} := by
    obtain ⟨a,rfl⟩ := reorient l ht
    refine ⟨u::t::a, List.nodup_cons.mpr ⟨hu,hn⟩, by rw [edges, add_comm], ?_⟩
    simp [ends, first, add_comm, Multiset.cons_swap]
  rcases Multiset.mem_add.mp ht with h|h
  · exact step p hn hu h
  · simpa using step p.reverse (by simpa) (by simpa) h

omit [DecidableEq V] in
theorem extend_free {u t : V} {F : Multiset (List V)} (hn : ∀ p ∈ F, p.Nodup)
    (hu : ∀ p ∈ F, u ∉ p) (ht : t ∈ F.bind ends) :
    ∃ F' : Multiset (List V), (∀ p ∈ F', p.Nodup) ∧ F'.card = F.card ∧
      F'.bind edges = F.bind edges + {s(u,t)} ∧ F'.bind ends + {t} = F.bind ends + {u} := by
  obtain ⟨p,hp,ht⟩ := Multiset.mem_bind.mp ht
  obtain ⟨q,hq,he,hend⟩ := extend_free_path (hn p hp) (hu p hp) ht
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hp
  refine ⟨q ::ₘ R, ?_, by simp, ?_, ?_⟩
  · intro l hl
    rcases Multiset.mem_cons.mp hl with rfl|hl
    · exact hq
    · exact hn l (Multiset.mem_cons_of_mem hl)
  · simp only [Multiset.cons_bind, he]; ac_rfl
  · simpa only [Multiset.cons_bind, add_comm, add_left_comm, add_assoc] using
      congrArg (· + R.bind ends) hend

/-- Add a missing edge `uv`, moving exactly one path endpoint from `v` to `u`. It suffices
that `v` and all old neighbors of `u` carry an endpoint. -/
theorem insert_edge {D : Multiset (List V)} {E : Finset (Sym2 V)} {u v : V}
    (he : D.bind edges = E.val) (hn : ∀ l ∈ D, l.Nodup) (hs : simple E)
    (huv : u ≠ v) (hm : s(u,v) ∉ E)
    (ha : ∀ z, z = v ∨ s(u,z) ∈ E → z ∈ D.bind ends) :
    ∃ D' : Multiset (List V), (∀ p ∈ D', p.Nodup) ∧ D'.card = D.card ∧
      D'.bind edges = D.bind edges + {s(u,v)} ∧ D'.bind ends + {v} = D.bind ends + {u} := by
  classical
  obtain ⟨F,A,rfl,hF⟩ := split_at D u
  let M := total slot A
  have hE : F.bind edges + total edges A + ((M.map Prod.fst).map (fun z => s(u,z))) = E.val := by
    simpa [Multiset.add_bind, edge_parts, M, add_assoc] using he
  have hr {z : V} (hz : z ∈ M.map Prod.fst) : s(u,z) ∈ E := by
    change s(u,z) ∈ E.val; rw [← hE]
    exact Multiset.mem_add.mpr (Or.inr <| Multiset.mem_map.mpr ⟨z,hz,rfl⟩)
  have hnr : (M.map Prod.fst).Nodup := by
    apply Multiset.Nodup.of_map (fun z => s(u,z)); apply Multiset.nodup_of_le _ E.nodup
    rw [← hE]; exact Multiset.le_add_left _ _
  have ha' : ∀ z ∈ v ::ₘ M.map Prod.fst, z ∈ F.bind ends ∨ z ∈ M.map Prod.snd := by
    intro z hz
    have hzero : z ≠ u := by
      rcases Multiset.mem_cons.mp hz with rfl|hz
      · exact huv.symm
      · rintro rfl; exact hs _ (hr hz)
    have h := ha z ((Multiset.mem_cons.mp hz).imp_right hr)
    rw [Multiset.add_bind, end_parts] at h
    rcases Multiset.mem_add.mp h with h|h
    · exact Or.inl h
    · exact Or.inr <| (Multiset.mem_add.mp h).resolve_left fun hh => hzero (mem_total_pad hh)
  obtain ⟨S,t,ht,_,hroot,htip⟩ := flips M (· ∈ F.bind ends) v hnr (fun h => hm (hr h)) ha'
  obtain ⟨F', hnF, hcF, heF, htF⟩ := extend_free (fun p hp => hn p (by simp [hp])) hF ht
  let B := A.map (turnPair S)
  have ec : total edges B = total edges A := turn_parts_edges ..
  have pc : total (pad u) B = total (pad u) A := turn_parts_pad ..
  have rs : total slot B = M.map (swapAt S) := turn_parts_slot ..
  refine ⟨F' + B.map (joinAt u), ?_, by simp [B,hcF], ?_, ?_⟩
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp|hp
    · exact hnF p hp
    · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨a,h,rfl⟩ := Multiset.mem_map.mp hb
      exact joinAt_turn_nodup _ _ _ <| hn _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨_,h,rfl⟩)))
  · have h := congrArg (Multiset.map fun z => s(u,z)) hroot
    simp only [Multiset.map_add, Multiset.map_singleton] at h
    simp only [Multiset.add_bind, edge_parts, ec, rs, heF]
    change _ = (F.bind edges + (total edges A + (M.map Prod.fst).map _)) + _
    simpa only [add_assoc, add_comm, add_left_comm] using
      congrArg (· + (F.bind edges + total edges A)) h
  · simp only [Multiset.add_bind, end_parts, pc, rs]
    change _ = (F.bind ends + (total (pad u) A + M.map Prod.snd)) + _
    -- The flip chain moves the missing tip to `t`; the free path moves it from `t` to `u`.
    calc
      _ = (F'.bind ends + ((M.map (swapAt S)).map Prod.snd + {v})) + total (pad u) A := by ac_rfl
      _ = (F'.bind ends + {t} + M.map Prod.snd) + total (pad u) A := by rw [htip]; ac_rfl
      _ = _ := by rw [htF]; ac_rfl

end EG.PathPack
