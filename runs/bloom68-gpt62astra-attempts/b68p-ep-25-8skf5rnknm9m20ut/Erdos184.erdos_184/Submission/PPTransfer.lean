import Submission.PPPaths

/-! Inserting one unused edge and transferring a single stop along it. -/
namespace EG184.PP

abbrev Family (V : Finset ℕ) := Multiset (Piece V)
variable {V : Finset ℕ}

def used (M : Family V) : Multiset (Sym2 ℕ) := M.bind (fun p => links p.word)
def starts (M : Family V) : Multiset ℕ := M.map Piece.start
def stops (M : Family V) : Multiset ℕ := M.map Piece.stop

@[simp] theorem used_cons (p : Piece V) (M : Family V) :
    used (p ::ₘ M) = links p.word + used M := Multiset.cons_bind ..
@[simp] theorem starts_cons (p : Piece V) (M : Family V) :
    starts (p ::ₘ M) = p.start ::ₘ starts M := Multiset.map_cons ..
@[simp] theorem stops_cons (p : Piece V) (M : Family V) :
    stops (p ::ₘ M) = p.stop ::ₘ stops M := Multiset.map_cons ..

private theorem endpoint_mem {x y : ℕ} {l : List ℕ} (h : s(x,y) ∈ links l) : y ∈ l := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    cases l with
    | nil => simp at h
    | cons w l =>
      rw [links_cons] at h
      rcases Multiset.mem_cons.mp h with he | he
      · have := Sym2.mem_iff.mp (he ▸ Sym2.mem_mk_right x y : y ∈ s(z,w))
        simp only [List.mem_cons]; tauto
      · exact List.mem_cons_of_mem _ (ih he)

theorem endpoint_in {M : Family V} {x y : ℕ} (h : s(x,y) ∈ used M) : y ∈ V := by
  obtain ⟨p, _, hp⟩ := Multiset.mem_bind.mp h
  exact p.verts _ (endpoint_mem hp)

/-- Only the neighbors of the target along *used* edges need standby stops.
Removing the selected path for the recursive call preserves this condition:
the vertex whose stop was removed has no used edge to the target. -/
theorem transfer (M : Family V) {u v : ℕ} (hv : v ∈ V) (hne : u ≠ v)
    (hd : (used M).Nodup) (hu : u ∈ stops M) (free : s(v,u) ∉ used M)
    (ready : ∀ x, s(v,x) ∈ used M → x ∈ stops M) :
    ∃ Q : Family V, starts Q = starts M ∧ u ::ₘ stops Q = v ::ₘ stops M ∧
      used Q = s(v,u) ::ₘ used M := by
  induction M using Multiset.strongInductionOn generalizing u with
  | _ M ih =>
    obtain ⟨p, hp, hstop⟩ := Multiset.mem_map.mp hu
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hp
    simp only [used_cons, starts_cons, stops_cons, hstop] at free ready hd ⊢
    by_cases hm : v ∈ p.word
    · obtain ⟨z, q, m, hz, hstart, hlast, hold, hnew⟩ := p.turn hm (hstop ▸ hne)
      have hvz : s(v,z) ∈ links p.word := by rw [hold]; exact Multiset.mem_cons_self ..
      have keep {x} (hx : s(v,x) ∈ links p.word + used R) : x ∈ stops R :=
        (Multiset.mem_cons.mp (ready x hx)).resolve_left (fun he => free (he ▸ hx))
      obtain ⟨R', hfst, hsnd, hedges⟩ := ih R (Multiset.lt_cons_self _ _) hz
        (Multiset.nodup_add.mp hd).2.1 (keep (Multiset.mem_add.mpr (Or.inl hvz)))
        (Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd) hvz)
        (fun x hx => keep (Multiset.mem_add.mpr (Or.inr hx)))
      refine ⟨q ::ₘ R', by simp [hstart, hfst], ?_, ?_⟩
      · rw [stops_cons, hlast, hsnd, Multiset.cons_swap]
      · rw [used_cons, hnew, hedges, hstop, hold, Multiset.cons_add, Multiset.add_cons,
          Multiset.cons_add]
    · obtain ⟨q, hstart, hlast, hedges⟩ := p.extend hv hm
      exact ⟨q ::ₘ R, by simp [hstart], by simp only [stops_cons, hlast, Multiset.cons_swap u v],
        by simp [hedges, hstop]⟩

/-- When every vertex has a standby stop, move one additional stop from `u` to `v`. -/
theorem advance {M : Family V} {base : Multiset ℕ} {u v : ℕ} (hv : v ∈ V)
    (hne : u ≠ v) (hs : stops M = u ::ₘ base) (allV : ∀ x ∈ V, x ∈ base)
    (hd : (used M).Nodup) (free : s(u,v) ∉ used M) :
    ∃ Q : Family V, starts Q = starts M ∧ stops Q = v ::ₘ base ∧ used Q = s(u,v) ::ₘ used M := by
  have hswap := Sym2.eq_swap (a := v) (b := u)
  obtain ⟨Q, hfst, hsnd, hedges⟩ := transfer M hv hne hd (hs ▸ Multiset.mem_cons_self ..)
    (hswap ▸ free) (fun x hx => hs ▸ Multiset.mem_cons_of_mem (allV x (endpoint_in hx)))
  rw [hs, Multiset.cons_swap v u, Multiset.cons_inj_right] at hsnd
  exact ⟨Q, hfst, hsnd, hswap ▸ hedges⟩

end EG184.PP
