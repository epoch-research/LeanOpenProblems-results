import Submission.Rows

/-! Independent endpoint banks would give free tiles for every letter and both
orientations, contradicting the lock. -/

namespace EP713
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ}
    {L M : V} {k : ℕ} {c : ℕ → V} {u v : Occ → V}

/-- Fit the rows one at a time, avoiding the bodies of all previous rows. -/
private lemma fit_rows (R : Room G d) (hz : d {L,M} = 0)
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : Disjoint (bank u) (bank v))
    (hl : Loose d ((range k).image c) (bank u ∪ bank v))
    (h : ∀ o, Link G d L M k c (u o) (v o)) (S : Finset Occ) :
    ∃ r : Occ → Route V, (∀ o ∈ S, Fitted G d L M k c u v o (r o)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint ((r i).body k) ((r j).body k) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨c,c,c⟩, by simp, by simp⟩
  | insert o S ho ih =>
    obtain ⟨r, hr, hdis⟩ := ih
    have hne {j : Occ} (hj : j ∈ S) : j ≠ o := fun e => ho (e ▸ hj)
    let P := S.biUnion fun j => (r j).body k
    have hp : ∀ w ∈ P, let A := {u o, v o} ∪ (range k).image c
        d A < d (insert w A) := by
      intro w hw
      obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
      exact (hr j hj).next o (hne hj).symm w hwj
    obtain ⟨q, hq, hP⟩ := fit_one R hz hu hv hd hl o (h o) P hp
    have hdq (j : Occ) (hj : j ∈ S) : Disjoint (q.body k) ((r j).body k) :=
      hP.mono_right (fun _ hw => mem_biUnion.mpr ⟨j, hj, hw⟩)
    refine ⟨Function.update r o q, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using hq
      · simpa only [Function.update_of_ne (hne hj)] using hr j hj
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
      · exact (hij rfl).elim
      · simpa only [Function.update_self, Function.update_of_ne (hne hj')] using hdq j hj'
      · simpa only [Function.update_self, Function.update_of_ne (hne hi')] using (hdq i hi').symm
      · simpa only [Function.update_of_ne (hne hi'), Function.update_of_ne (hne hj')] using
          hdis i hi' j hj' hij

private def fittedTile (r : Occ → Route V) (c : ℕ → V) : Tile V where
  p i o := (r o).p i
  t i o := (r o).t i
  c := c

private lemma fitted_valid {r : Occ → Route V}
    (hr : ∀ o, Fitted G d L M k c u v o (r o))
    (hd : ∀ i j, i ≠ j → Disjoint ((r i).body k) ((r j).body k)) :
    (fittedTile r c).Valid G L M k := by
  have same {o z : Occ} {x y : V} (hx : x ∈ (r o).body k) (hy : y ∈ (r z).body k)
      (e : x = y) : o = z := by
    by_contra hne
    exact disjoint_left.mp (hd o z hne) hx (e.symm ▸ hy)
  let w : Occ := (false, false)
  constructor <;> dsimp only [fittedTile]
  · exact fun i hi o => (hr o).neat.on_car i hi
  · exact fun i hi o => (hr o).neat.left i hi
  · exact fun i hi o => (hr o).neat.right i hi
  · intro i hi o
    rw [← (hr o).colors i hi]
    exact (hr o).neat.center i hi
  · intro i j hi hj o z e
    have he := same ((r o).p_mem hi) ((r z).p_mem hj) e
    subst z
    exact ⟨(hr o).neat.pp i j hi hj e, rfl⟩
  · intro i j hi hj o z e
    have he := same ((r o).t_mem hi) ((r z).t_mem hj) e
    subst z
    exact ⟨(hr o).neat.tt i j hi hj e, rfl⟩
  · intro i j hi hj e
    rw [← (hr w).colors i hi, ← (hr w).colors j hj] at e
    exact (hr w).neat.cc i j hi hj e
  · intro i j hi hj o z e
    have he := same ((r o).p_mem hi) ((r z).t_mem hj) e
    subst z
    exact (hr o).neat.pt i j hi hj e
  · intro i j hi hj o
    rw [← (hr o).colors j hj]
    exact (hr o).neat.pc i j hi hj
  · intro i j hi hj o
    rw [← (hr o).colors j hj]
    exact (hr o).neat.tc i j hi hj
  · exact fun i hi o => (hr o).neat.avoid _ (mem_union_left _ ((r o).p_mem hi))
  · exact fun i hi o => (hr o).neat.avoid _ (mem_union_left _ ((r o).t_mem hi))
  · intro i hi
    rw [← (hr w).colors i hi]
    exact (hr w).neat.avoid _ (mem_union_right _ ((r w).c_mem hi))

/-- A tag on the opposite side is either a center or a row vertex distinct
from that row's endpoint on the given side. -/
private lemma fitted_tags {r : Occ → Route V} (hk : 0 < k)
    (hr : ∀ o, Fitted G d L M k c u v o (r o)) (b : Bool) (w : V)
    (hw : w ∈ (fittedTile r c).tags k (!b)) :
    w ∈ (range k).image c ∨ ∃ o, w ∈ (r o).body k ∧ w ≠ (fittedTile r c).side k b o := by
  rcases mem_union.mp hw with hw | hw
  · obtain ⟨o, rfl⟩ := mem_bank.mp hw
    have hne : (r o).p 0 ≠ (r o).p k := fun e => hk.ne ((hr o).neat.pp 0 k hk.le le_rfl e)
    cases b
    · exact .inr ⟨o, (r o).p_mem le_rfl, hne.symm⟩
    · exact .inr ⟨o, (r o).p_mem hk.le, hne⟩
  · rcases Tile.mem_core.mp hw with ⟨i, hi, rfl⟩ | ⟨i, o, hi, rfl⟩ | ⟨i, o, hi, hik, rfl⟩
    · exact .inl (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩)
    · refine .inr ⟨o, (r o).t_mem hi, ?_⟩
      cases b
      · exact ((hr o).neat.pt 0 i hk.le hi).symm
      · exact ((hr o).neat.pt k i le_rfl hi).symm
    · refine .inr ⟨o, (r o).p_mem hik.le, ?_⟩
      cases b
      · exact fun e => hi.ne' ((hr o).neat.pp i 0 hik.le hk.le e)
      · exact fun e => hik.ne ((hr o).neat.pp i k hik.le le_rfl e)

/-- Independent banks with a common center list and links between corresponding
coordinates support a tile free over either bank. -/
private lemma linked_tile (R : Room G d) (hz : d {L,M} = 0) (hk : 0 < k)
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : Disjoint (bank u) (bank v))
    (hl : Loose d ((range k).image c) (bank u ∪ bank v))
    (hc : ∀ w ∈ (range k).image c, 0 < d {w})
    (h : ∀ o, Link G d L M k c (u o) (v o)) : FreeTile G d L M k u v := by
  obtain ⟨r, hfit, hdis⟩ := fit_rows R hz hu hv hd hl h univ
  have hr (o : Occ) := hfit o (mem_univ _)
  let a := fittedTile r c
  have h0 : a.p 0 = u := funext fun o => (hr o).start
  have h1 : a.p k = v := funext fun o => (hr o).finish
  have ha : a.Valid G L M k := fitted_valid hr (fun i j => hdis i (mem_univ _) j (mem_univ _))
  refine ⟨a, ha, h0, h1, ?_⟩
  intro b w hw
  have lift (B : Finset V) (hg : d B < d (insert w B)) :
      d (insert L (insert M B)) < d (insert w (insert L (insert M B))) := by
    dcalc [hg, R.null_union hz B, R.null_union hz (insert w B)]
  apply lift (bank (a.side k b))
  rcases fitted_tags hk hr b w hw with hcol | ⟨o, ho, hne⟩
  · have hB : bank (a.side k b) ⊆ bank u ∪ bank v := by
      cases b
      · rw [show a.side k false = u from h0]
        exact subset_union_left
      · rw [show a.side k true = v from h1]
        exact subset_union_right
    have hs : {w} ⊆ (range k).image c ∪ (bank u ∪ bank v) :=
      singleton_subset_iff.mpr (mem_union_left _ hcol)
    have hn : w ∉ bank (a.side k b) := fun hm => disjoint_left.mp (hl.disj R.toIsDim) hcol (hB hm)
    have he := hl.add R.toIsDim hB hs (disjoint_singleton_right.mpr hn)
    rw [union_singleton] at he
    rw [he]
    exact lt_add_of_pos_right _ (hc w hcol)
  · cases b
    · rw [show (fittedTile r c).side k false = u from h0] at hne
      rw [show a.side k false = u from h0]
      exact (hr o).left w ho hne
    · rw [show (fittedTile r c).side k true = v from h1] at hne
      rw [show a.side k true = v from h1]
      exact (hr o).right w ho hne

private lemma index_bank {α : Type} [Fintype α] {S : Finset V} (h : Fintype.card α ≤ S.card) :
    ∃ x : α → V, Function.Injective x ∧ ∀ i, x i ∈ S := by
  obtain ⟨e⟩ : Nonempty (α ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

/-- Independence of the two endpoints over the centers would propagate the
original live route to a complete grid of links, contradicting `Locked`. -/
theorem noGrid (R : Room G d) : NoGrid G d := by
  intro L M hLM hz k hk r hn hl he
  have hb : d ({r.p 0,r.p k} ∪ r.colors k) = d {r.p 0} + d {r.p k} + d (r.colors k) := by
    rw [insert_union, singleton_union]
    exact he
  have link : Link G d L M k r.c (r.p 0) (r.p k) := ⟨r, hn, hl, rfl, rfl, fun _ _ => rfl⟩
  obtain ⟨X, Y, hX, hY, hd, hfree, hall⟩ := grid_clones (C := r.colors k) R hz
    (Link G d L M k r.c) (fun _ hf hL hM hc _ _ h => h.map hf hL hM hc)
    link (hl.p_pos R.toIsDim hk.le) (hl.p_pos R.toIsDim le_rfl) hb
    (Fintype.card Joint) (Fintype.card (Letter × Occ))
  obtain ⟨x, hx, hxX⟩ := index_bank hX
  obtain ⟨z, hz', hzY⟩ := index_bank hY
  let y : Letter → Occ → V := fun s o => z (s, o)
  have hy (s : Letter) (o : Occ) : y s o ∈ Y := hzY (s, o)
  have hxy (j : Joint) (s : Letter) (o : Occ) : x j ≠ y s o :=
    fun e => disjoint_left.mp hd (hxX j) (e.symm ▸ hy s o)
  have hstart (j : Joint) : (x j ≠ L ∧ x j ≠ M) ∧ G.Adj L (x j) := by
    obtain ⟨a, ha, _, h0, _⟩ := hall _ (hxX j) _ (hzY default)
    rw [← h0]
    exact ⟨ha.avoid _ (mem_union_left _ (a.p_mem hk.le)), ha.on_car 0 hk.le⟩
  apply R.locked k hk L M hLM x y hx hz' hxy (fun j => (hstart j).1) (fun j => (hstart j).2)
  intro s b
  let u : Occ → V := fun o => x (port s b o)
  have hu : Function.Injective u := by
    intro i j h
    have e : (b, i) = (b, j) := port_injective s (hx h)
    exact congrArg Prod.snd e
  have hv : Function.Injective (y s) := by
    intro i j h
    have e : (s, i) = (s, j) := hz' h
    exact congrArg Prod.snd e
  have huX : bank u ⊆ X := by
    intro w hw
    obtain ⟨o, rfl⟩ := mem_bank.mp hw
    exact hxX (port s b o)
  have hvY : bank (y s) ⊆ Y := by
    intro w hw
    obtain ⟨o, rfl⟩ := mem_bank.mp hw
    exact hy s o
  exact linked_tile (c := r.c) R hz hk hu hv (Disjoint.mono huX hvY hd)
    (hfree.sub R.toIsDim (union_subset_union huX hvY)) hl.colors
    (fun o => hall _ (hxX (port s b o)) _ (hy s o))

end EP713
