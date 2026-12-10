import Submission.Configuration

/-! # Extending an ordered configuration by one leaf

A successful test splits the free list into rejections, the first neighbor of the
parent's image, and the untested suffix. The new bin stores the rejections in their
original order, so removing the leaf recovers the entire free list.
-/

namespace Erdos548.Count

open Function (update)

section

variable {R V : Type*}

/-- A split of a list at its first element satisfying `P`. -/
@[ext] private structure FirstCut (P : V → Prop) (l : List V) where
  skipped : List V
  vertex : V
  remain : List V
  decomp : l = skipped ++ vertex :: remain
  missed : ∀ b ∈ skipped, ¬ P b
  found : P vertex

private theorem cutHit {P : V → Prop} {l : List V} (s : FirstCut P l) : ∃ a ∈ l, P a := by
  obtain ⟨F, a, L, rfl, _, ha⟩ := s
  exact ⟨a, by simp, ha⟩

private noncomputable def firstCut {P : V → Prop} {l : List V} (h : ∃ a ∈ l, P a) :
    FirstCut P l := by
  classical
  let test (b : V) := decide (¬ P b)
  have hn : l.dropWhile test ≠ [] := by
    obtain ⟨b, hb, hP⟩ := h
    intro e
    simpa [test, hP] using List.dropWhile_eq_nil_iff.mp e b hb
  refine ⟨l.takeWhile test, (l.dropWhile test).head hn, (l.dropWhile test).tail, ?_, ?_, ?_⟩
  · rw [List.cons_head_tail, List.takeWhile_append_dropWhile]
  · intro b hb
    simpa [test] using List.mem_takeWhile_imp hb
  · simpa [test] using List.head_dropWhile_not test hn

/-- In particular, prepending any all-rejected prefix to a successful test and a
suffix gives back exactly that split. -/
private theorem firstCut_eq {P : V → Prop} {l : List V} (h : ∃ a ∈ l, P a)
    (s : FirstCut P l) : firstCut h = s := by
  classical
  obtain ⟨F, a, L, rfl, hF, ha⟩ := s
  let test (b : V) := decide (¬ P b)
  have hF' : ∀ b ∈ F, test b = true := fun b hb ↦ by simp [test, hF b hb]
  have ha' : ¬ test a := by simp [test, ha]
  have ht : (F ++ a :: L).takeWhile test = F := by
    rw [List.takeWhile_append_of_pos hF', List.takeWhile_cons_of_neg ha', List.append_nil]
  have hd : (F ++ a :: L).dropWhile test = a :: L := by
    rw [List.dropWhile_append_of_pos hF', List.dropWhile_cons_of_neg ha']
  apply FirstCut.ext
  · exact ht
  · change ((F ++ a :: L).dropWhile test).head _ = a
    simp [hd]
  · change ((F ++ a :: L).dropWhile test).tail = L
    rw [hd, List.tail_cons]

variable [Fintype R] [DecidableEq R]

private def mass (S : Finset R) (img : R → V) (bins : R → List (List V))
    (free rest : List V) : Multiset V :=
  S.val.map img + (∑ v, ((bins v).flatten : Multiset V)) + (free : Multiset V) + rest

/-- Moving a prefix into the parent's bins and the next vertex into the image
preserves the accounting identity, without assuming the image is injective. -/
private theorem mass_step {S : Finset R} {x : R} (hx : x ∉ S) (p : R) (img : R → V)
    (bins : R → List (List V)) (F : List V) (a : V) (L rest : List V) :
    mass (insert x S) (update img x a) (update bins p (F :: bins p)) L rest =
      mass S img bins (F ++ a :: L) rest := by
  have hmap : S.val.map (update img x a) = S.val.map img := by
    refine Multiset.map_congr rfl fun v hv ↦ Function.update_of_ne ?_ _ _
    exact fun h ↦ hx (h ▸ hv)
  have hbin (v : R) : (((update bins p (F :: bins p) v).flatten) : Multiset V) =
      (if v = p then (F : Multiset V) else 0) + ((bins v).flatten : Multiset V) := by
    rcases eq_or_ne v p with rfl | hv
    · rw [Function.update_self, List.flatten_cons, ← Multiset.coe_add, if_pos rfl]
    · simp [hv]
  unfold mass
  rw [Finset.insert_val_of_notMem hx, Multiset.map_cons, Function.update_self, hmap]
  simp only [hbin, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  ac_rfl

variable [Fintype V] [Inhabited V]
variable {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {q : R → ℕ} {two : Bool}
variable {p x : R}

private def grow (hp : p ∈ S) (hx : x ∉ S) (hq : q x = 0)
    (hl : ∀ v ∈ S, T.Adj x v ↔ v = p) (c : Config T G S q two)
    (s : FirstCut (G.Adj (c.img p)) c.free) : Config T G (insert x S) (bump q p) two := by
  have ne_x (v : R) (hv : v ∈ S) : v ≠ x := fun h ↦ hx (h ▸ hv)
  have hempty : c.bins x = [] := List.eq_nil_of_length_eq_zero ((c.lengths x).trans hq)
  exact
    { img := update c.img x s.vertex
      bins := update c.bins p (s.skipped :: c.bins p)
      free := s.remain
      rest := c.rest
      inactive := by
        intro v hv
        obtain ⟨hvx, hvS⟩ : v ≠ x ∧ v ∉ S := by simpa only [Finset.mem_insert, not_or] using hv
        simpa only [Function.update_of_ne hvx] using c.inactive v hvS
      lengths := by
        intro v
        rcases eq_or_ne v p with rfl | hv
        · simp [bump, c.lengths]
        · simp [bump, hv, c.lengths]
      closed := c.closed
      adj := by
        intro v hv w hw e
        rcases Finset.mem_insert.mp hv with hvx | hvS
        · subst v
          have hwS := (Finset.mem_insert.mp hw).resolve_left e.ne.symm
          have hwp := (hl w hwS).mp e
          subst w
          simpa only [Function.update_self, Function.update_of_ne (ne_x p hp)] using s.found.symm
        · rcases Finset.mem_insert.mp hw with hwx | hwS
          · subst w
            have hvp := (hl v hvS).mp e.symm
            subst v
            simpa only [Function.update_self, Function.update_of_ne (ne_x p hp)] using s.found
          · simpa only [Function.update_of_ne (ne_x v hvS), Function.update_of_ne (ne_x w hwS)]
              using c.adj v hvS w hwS e
      avoid := by
        intro v l hlb b hb
        by_cases hvp : v = p
        · subst v
          rw [Function.update_self, List.mem_cons] at hlb
          rw [Function.update_of_ne (ne_x p hp)]
          rcases hlb with rfl | hlb
          · exact s.missed b hb
          · exact c.avoid p l hlb b hb
        · rw [Function.update_of_ne hvp] at hlb
          by_cases hvx : v = x
          · subst v
            simp [hempty] at hlb
          · simpa only [Function.update_of_ne hvx] using c.avoid v l hlb b hb
      full := by
        change mass (insert x S) _ _ _ _ = _
        rw [mass_step hx, ← s.decomp]
        exact c.full }

/-- Pop the newest parent bin. Besides the old configuration, keep the cut that
certifies its hit: its three data fields are all read directly from `d`. -/
private def shrink (hp : p ∈ S) (hx : x ∉ S) (hq : q x = 0)
    (hl : ∀ v ∈ S, T.Adj x v ↔ v = p) (d : Config T G (insert x S) (bump q p) two) :
    Σ c : Config T G S q two, FirstCut (G.Adj (c.img p)) c.free := by
  have ne_x (v : R) (hv : v ∈ S) : v ≠ x := fun h ↦ hx (h ▸ hv)
  have hxp := (ne_x p hp).symm
  have hn : d.bins p ≠ [] := by
    intro h
    simpa [bump, h] using d.lengths p
  have hempty : d.bins x = [] := List.eq_nil_of_length_eq_zero (by
    simpa [bump, hxp, hq] using d.lengths x)
  let F := (d.bins p).head hn
  let img := update d.img x default
  let bins := update d.bins p (d.bins p).tail
  let c : Config T G S q two :=
    { img := img
      bins := bins
      free := F ++ d.img x :: d.free
      rest := d.rest
      inactive := by
        intro v hv
        by_cases hvx : v = x
        · subst v; simp [img]
        · have hv' : v ∉ insert x S := by simp [hvx, hv]
          simpa [img, hvx] using d.inactive v hv'
      lengths := by
        intro v
        rcases eq_or_ne v p with rfl | hv
        · simp [bins, List.length_tail, d.lengths, bump]
        · simp [bins, hv, d.lengths, bump]
      closed := d.closed
      adj := by
        intro v hv w hw e
        simpa [img, ne_x v hv, ne_x w hw] using
          d.adj v (Finset.mem_insert_of_mem hv) w (Finset.mem_insert_of_mem hw) e
      avoid := by
        intro v l hlb b hb
        by_cases hvx : v = x
        · subst v; simp [bins, hxp, hempty] at hlb
        · rw [show img v = d.img v from Function.update_of_ne hvx _ _]
          apply d.avoid v l _ b hb
          by_cases hvp : v = p
          · subst v
            exact List.mem_of_mem_tail (by simpa [bins] using hlb)
          · simpa [bins, hvp] using hlb
      full := by
        change mass S img bins (F ++ d.img x :: d.free) d.rest = _
        rw [← mass_step hx p img bins F (d.img x) d.free d.rest]
        simpa only [img, bins, F, Function.update_self, Function.update_idem, List.cons_head_tail,
          Function.update_eq_self, mass] using d.full }
  refine ⟨c, F, d.img x, d.free, rfl, ?_, ?_⟩
  · intro b hb
    change ¬ G.Adj (img p) b
    simpa [img, ne_x p hp] using d.avoid p F (List.head_mem hn) b hb
  · change G.Adj (img p) (d.img x)
    simpa [img, ne_x p hp] using (d.adj x (Finset.mem_insert_self x S) p
      (Finset.mem_insert_of_mem hp) ((hl p hp).mpr rfl)).symm

end

/-- Extending at the first free neighbor of `img p` is reversible: the newest
bin at `p` records exactly the portion of the free list skipped in that test. -/
noncomputable def leafEquiv {R V : Type*} [Fintype R] [Fintype V] [Inhabited V] [DecidableEq R]
    (T : SimpleGraph R) (G : SimpleGraph V) (S : Finset R) (q : R → ℕ) (two : Bool)
    (p x : R) (hp : p ∈ S) (hx : x ∉ S) (hq : q x = 0)
    (hl : ∀ v ∈ S, T.Adj x v ↔ v = p) :
    {c : Config T G S q two // Hit c p} ≃ Config T G (insert x S) (bump q p) two where
  toFun c := grow hp hx hq hl c.val (firstCut c.property)
  invFun d := ⟨(shrink hp hx hq hl d).1, cutHit (shrink hp hx hq hl d).2⟩
  left_inv c := by
    let s := firstCut c.property
    apply Subtype.ext
    change (shrink hp hx hq hl (grow hp hx hq hl c.val s)).1 = c.val
    apply Config.ext
    · change update (update c.val.img x s.vertex) x default = c.val.img
      simp [c.val.inactive x hx]
    · change update (update c.val.bins p (s.skipped :: c.val.bins p)) p
        (update c.val.bins p (s.skipped :: c.val.bins p) p).tail = c.val.bins
      simp
    · change (update c.val.bins p (s.skipped :: c.val.bins p) p).head _ ++
        update c.val.img x s.vertex x :: s.remain = c.val.free
      simpa only [Function.update_self, List.head_cons] using s.decomp.symm
    · rfl
  right_inv d := by
    let z := shrink hp hx hq hl d
    change grow hp hx hq hl z.1 (firstCut (cutHit z.2)) = d
    rw [firstCut_eq _ z.2]
    apply Config.ext
    · change update (update d.img x default) x (d.img x) = d.img
      simp
    · change update (update d.bins p (d.bins p).tail) p
        ((d.bins p).head _ :: update d.bins p (d.bins p).tail p) = d.bins
      simp [List.cons_head_tail]
    · rfl
    · rfl

end Erdos548.Count
