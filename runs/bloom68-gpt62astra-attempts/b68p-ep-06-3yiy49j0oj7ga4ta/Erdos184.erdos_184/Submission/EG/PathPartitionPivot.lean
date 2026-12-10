import Submission.EG.PathPartitionBasic
import Submission.EG.PathPartitionArms

/-! # Adding a missing edge by rotations at a pivot

Split every path through `u` into its two outward arms. Each nonempty arm
contributes one edge at `u`, and may be independently reversed without changing
the vertex set or violating simplicity. The arm lemma says which arms to flip.
-/
namespace EG.PathPartition

private abbrev Split := List ℕ × List ℕ
private def plug (u : ℕ) (c : Split) := c.1.reverse ++ u :: c.2
private def ports (l : List ℕ) : Arms :=
  if h : l = [] then 0 else {(l.head h, l.getLast h)}
private def cap (u : ℕ) (l : List ℕ) : Multiset ℕ := if l = [] then {u} else 0
private def twist (T : Finset ℕ) (l : List ℕ) :=
  if l.head?.any (· ∈ T) then l.reverse else l
private def alter (T : Finset ℕ) (c : Split) : Split := (twist T c.1, twist T c.2)
private abbrev spokes (u : ℕ) (A : Arms) := (near A).map (fun x => s(u,x))

private theorem twist_perm (T : Finset ℕ) (l : List ℕ) : (twist T l).Perm l := by
  unfold twist; split <;> simp [List.reverse_perm]

private theorem valid_alter {S : Finset ℕ} {u : ℕ} {c : Split} (T : Finset ℕ)
    (h : Valid S (plug u c)) : Valid S (plug u (alter T c)) := by
  have hp : (plug u (alter T c)).Perm (plug u c) :=
    ((List.reverse_perm _).trans ((twist_perm T c.1).trans (List.reverse_perm _).symm)).append
      ((twist_perm T c.2).cons u)
  exact ⟨by simp [plug], hp.nodup_iff.mpr h.2.1, fun x hx => h.2.2 x (hp.mem_iff.mp hx)⟩

private theorem ports_twist (T : Finset ℕ) (l : List ℕ) :
    ports (twist T l) = (ports l).map (turn T) := by
  cases l with
  | nil => simp [twist, ports]
  | cons a l => by_cases h : a ∈ T <;> simp [twist, ports, h, turn, -List.reverse_cons]

private theorem cap_twist (u : ℕ) (T : Finset ℕ) (l : List ℕ) : cap u (twist T l) = cap u l := by
  unfold twist; split <;> simp [cap]

private theorem links_twist (T : Finset ℕ) (l : List ℕ) : links (twist T l) = links l := by
  unfold twist; split <;> simp

private theorem links_arm (u : ℕ) (l : List ℕ) : links (u :: l) = links l + spokes u (ports l) := by
  cases l <;> simp [ports, spokes, near, add_comm]

private theorem links_plug (u : ℕ) (a b : List ℕ) :
    links (plug u (a,b)) = (links a + links b) + spokes u (ports a + ports b) := by
  rw [plug, links_glue]; change links (a.reverse ++ [u]) + links (u :: b) = _
  rw [← List.reverse_cons, links_reverse, links_arm, links_arm]
  simp only [spokes, near, Multiset.map_add]; ac_rfl

private theorem tips_plug (u : ℕ) (a b : List ℕ) :
    tips (plug u (a,b)) = (cap u a + cap u b) + far (ports a + ports b) := by
  cases a <;> cases b <;>
    simp [tips, plug, cap, ports, far, List.getLast?_eq_some_getLast, -List.reverse_cons, add_comm]

private def records (C : Multiset Split) := C.bind fun c => ports c.1 + ports c.2
private def core (C : Multiset Split) := C.bind fun c => links c.1 + links c.2
private def caps (u : ℕ) (C : Multiset Split) := C.bind fun c => cap u c.1 + cap u c.2
private def rebuilt (u : ℕ) (T : Finset ℕ) (C : Multiset Split) : Family :=
  C.map fun c => plug u (alter T c)

private theorem used_rebuilt (u : ℕ) (T : Finset ℕ) (C : Multiset Split) :
    used (rebuilt u T C) = core C + spokes u ((records C).map (turn T)) := by
  induction C using Multiset.induction with
  | empty => simp [used, rebuilt, core, records, spokes, near]
  | cons c C ih =>
    simp only [used, rebuilt, Multiset.map_cons, Multiset.cons_bind] at ih ⊢
    rw [alter, links_plug, links_twist, links_twist, ports_twist, ports_twist, ih]
    simp only [core, records, spokes, near, Multiset.cons_bind, Multiset.map_add]; ac_rfl

private theorem ends_rebuilt (u : ℕ) (T : Finset ℕ) (C : Multiset Split) :
    ends (rebuilt u T C) = caps u C + far ((records C).map (turn T)) := by
  induction C using Multiset.induction with
  | empty => simp [ends, rebuilt, caps, records, far]
  | cons c C ih =>
    simp only [ends, rebuilt, Multiset.map_cons, Multiset.cons_bind] at ih ⊢
    rw [alter, tips_plug, cap_twist, cap_twist, ports_twist, ports_twist, ih]
    simp only [caps, records, far, Multiset.cons_bind, Multiset.map_add]; ac_rfl

private theorem mem_caps {u x : ℕ} {C : Multiset Split} (hx : x ∈ caps u C) : x = u := by
  obtain ⟨c, _, hc⟩ := Multiset.mem_bind.mp hx
  rcases Multiset.mem_add.mp hc with h | h <;> unfold cap at h <;> split at h <;> simp_all

private theorem split_family (u : ℕ) (P : Family) :
    ∃ F : Family, ∃ C : Multiset Split,
      P = F + C.map (plug u) ∧ ∀ l ∈ F, u ∉ l := by
  induction P using Multiset.induction with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons l P ih =>
    obtain ⟨F, C, rfl, hF⟩ := ih
    by_cases h : u ∈ l
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
      exact ⟨F, (a.reverse,b) ::ₘ C, by simp [plug, Multiset.add_cons], hF⟩
    · exact ⟨l ::ₘ F, C, by simp [Multiset.cons_add], by simpa [h] using hF⟩

private theorem rebuilt_empty (u : ℕ) (C : Multiset Split) : rebuilt u ∅ C = C.map (plug u) := by
  unfold rebuilt; apply Multiset.map_congr rfl; rintro ⟨a,b⟩ _
  simp [alter, twist]

/-- The no-passing-neighbour case of the edge-addition lemma. The end
multiset gains `u` and loses `v`; the edge multiset gains exactly `s(u,v)`. -/
theorem add_at_pivot {S : Finset ℕ} {P : Family} {u v : ℕ}
    (hp : Sound S P) (hu : u ∈ S) (hne : v ≠ u) (hm : s(u,v) ∉ used P)
    (hn : (used P).Nodup) (hv : v ∈ ends P)
    (supply : ∀ w, s(u,w) ∈ used P → w ≠ u ∧ w ∈ ends P) :
    ∃ Q, Sound S Q ∧ used Q = used P + {s(u,v)} ∧ ends Q + {v} = ends P + {u} := by
  obtain ⟨F, C, hP, hF⟩ := split_family u P
  have hFC := sound_add.mp (hP ▸ hp)
  let A := records C
  have u0 : used P = (used F + core C) + spokes u A := by
    rw [hP, ← rebuilt_empty, show used (F + rebuilt u ∅ C) = used F + used (rebuilt u ∅ C) from Multiset.add_bind .., used_rebuilt]
    simp [A, turn, spokes, near, add_assoc]
  have e0 : ends P = (ends F + caps u C) + far A := by
    rw [hP, ← rebuilt_empty, show ends (F + rebuilt u ∅ C) = ends F + ends (rebuilt u ∅ C) from Multiset.add_bind .., ends_rebuilt]
    simp [A, turn, far, add_assoc]
  have adj {w : ℕ} (hw : w ∈ near A) : s(u,w) ∈ used P := by
    rw [u0]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ hw))
  have available {w : ℕ} (hw : w ≠ u) (ht : w ∈ ends P) : w ∈ ends F + far A := by
    rw [e0, Multiset.mem_add, Multiset.mem_add] at ht
    rw [Multiset.mem_add]; rcases ht with (h | h) | h
    · exact .inl h
    · exact (hw (mem_caps h)).elim
    · exact .inr h
  have hnod := (Multiset.nodup_add.mp (u0 ▸ hn)).2.1.of_map (fun x => s(u,x))
  obtain ⟨T, t, ht, rot⟩ := augment_arms A (ends F) v hnod (fun h => hm (adj h))
    (available hne hv) (fun w hw => available (supply w (adj hw)).1 (supply w (adj hw)).2)
  let A' := A.map (turn T)
  have hnrot : spokes u A' + {s(u,t)} = spokes u A + {s(u,v)} := by
    simpa only [Multiset.map_add, Multiset.map_singleton] using
      congrArg (Multiset.map (fun x => s(u,x))) rot
  have hfrot : far A' + {v} = far A + {t} := by
    apply add_left_cancel (a := near A)
    calc near A + (far A' + {v}) = (near A + {v}) + far A' := by ac_rfl
         _ = (near A' + {t}) + far A' := by rw [rot]
         _ = (near A' + far A') + {t} := by ac_rfl
         _ = _ := by rw [turn_conserves A T]; ac_rfl
  obtain ⟨F', hf', uf', ef'⟩ := extend_family hFC.1 ht hu hF
  refine ⟨F' + rebuilt u T C, sound_add.mpr ⟨hf', ?_⟩, ?_, ?_⟩
  · intro q hq; obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hq
    exact valid_alter T (hFC.2 _ (Multiset.mem_map_of_mem _ hc))
  · rw [show used (F' + rebuilt u T C) = used F' + used (rebuilt u T C) from Multiset.add_bind ..]
    rw [uf', used_rebuilt, u0]
    change (used F + {s(u,t)}) + (core C + spokes u A') = _
    calc _ = (used F + core C) + (spokes u A' + {s(u,t)}) := by ac_rfl
         _ = _ := by rw [hnrot]; ac_rfl
  · rw [show ends (F' + rebuilt u T C) = ends F' + ends (rebuilt u T C) from Multiset.add_bind ..]
    rw [ends_rebuilt, e0]
    change (ends F' + (caps u C + far A')) + {v} = _
    calc _ = ends F' + caps u C + (far A' + {v}) := by ac_rfl
         _ = (ends F' + {t}) + (caps u C + far A) := by rw [hfrot]; ac_rfl
         _ = _ := by rw [ef']; ac_rfl

end EG.PathPartition
