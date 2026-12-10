import Submission.PPTransfer

/-! The two tokens per vertex and their propagation along trails. -/
namespace EG184.PP

variable {V : Finset ℕ}

/-- The balanced start and stop multiset: two of each vertex. -/
def tokens (V : Finset ℕ) := V.val + V.val

theorem initial (V : Finset ℕ) : ∃ M : Family V,
    starts M = tokens V ∧ stops M = tokens V ∧ used M = 0 := by
  let one : Family V := V.val.attach.map (fun x => Piece.trivial x.val x.2)
  have hf : starts one = V.val := by
    unfold starts one; rw [Multiset.map_map]; exact Multiset.attach_map_val _
  have hs : stops one = V.val := by
    unfold stops one; rw [Multiset.map_map]; exact Multiset.attach_map_val _
  have he : used one = 0 := by simp [one, used, Multiset.bind_map, Piece.trivial]
  exact ⟨one + one, by simpa [starts, tokens] using congrArg₂ (· + ·) hf hf,
    by simpa [stops, tokens] using congrArg₂ (· + ·) hs hs,
    by change (one + one).bind _ = 0; rw [Multiset.add_bind]; change used one + used one = 0; simp [he]⟩

open SimpleGraph

/-- There is one mobile stop at the current vertex and a fixed multiset of
standby stops meeting every vertex. Pass the mobile stop along the walk. -/
theorem absorbWalk {G : SimpleGraph ℕ} (inside : ∀ {a b}, G.Adj a b → b ∈ V)
    {x y : ℕ} (w : G.Walk x y) {M : Family V} {base : Multiset ℕ}
    (allV : ∀ a ∈ V, a ∈ base) (hs : stops M = x ::ₘ base)
    (hd : ((w.edges : Multiset (Sym2 ℕ)) + used M).Nodup) :
    ∃ Q : Family V, starts Q = starts M ∧ stops Q = y ::ₘ base ∧
      used Q = (w.edges : Multiset (Sym2 ℕ)) + used M := by
  induction w generalizing M with
  | nil => exact ⟨M, rfl, hs, by simp⟩
  | @cons x z y h w ih =>
    have hd' : (s(x,z) ::ₘ ((w.edges : Multiset (Sym2 ℕ)) + used M)).Nodup := by
      simpa only [Walk.edges_cons, ← Multiset.cons_coe, Multiset.cons_add] using hd
    obtain ⟨free, hrest⟩ := Multiset.nodup_cons.mp hd'
    obtain ⟨R, hfst, hsnd, he⟩ := advance (inside h) h.ne hs allV
      (Multiset.nodup_add.mp hrest).2.1 (fun hm => free (Multiset.mem_add.mpr (Or.inr hm)))
    obtain ⟨Q, hfst', hsnd', he'⟩ := ih hsnd (by simpa [he] using hd')
    exact ⟨Q, hfst'.trans hfst, hsnd', by simp only [he', he, Walk.edges_cons, ← Multiset.cons_coe,
      Multiset.cons_add, Multiset.add_cons]⟩

/-- Once the mobile stop comes back to the first vertex, the stop counts are
balanced again. -/
theorem absorbClosed {G : SimpleGraph ℕ} (inside : ∀ {a b}, G.Adj a b → b ∈ V)
    {x : ℕ} (hx : x ∈ V) (w : G.Walk x x) {M : Family V} (hs : stops M = tokens V)
    (hd : ((w.edges : Multiset (Sym2 ℕ)) + used M).Nodup) :
    ∃ Q : Family V, starts Q = starts M ∧ stops Q = tokens V ∧
      used Q = (w.edges : Multiset (Sym2 ℕ)) + used M := by
  let base := V.val + V.val.erase x
  have he : x ::ₘ base = tokens V := by
    unfold base tokens; rw [← Multiset.add_cons, Multiset.cons_erase hx]
  have allV : ∀ a ∈ V, a ∈ base := fun _ ha => Multiset.mem_add.mpr (Or.inl ha)
  obtain ⟨Q, hfst, hsnd, hedges⟩ := absorbWalk inside w allV (hs.trans he.symm) hd
  exact ⟨Q, hfst, hsnd.trans he, hedges⟩

end EG184.PP
