import Submission.LiftProjection
import Submission.LiftFamily

/-! # Expanding one private bucket

Only nonsingleton pieces that actually visit `p` are requests. They are
routed simultaneously, after both port multiplicities have been charged to
their two different original edges. `Tracks` records each retained edge's
piece, including for pieces that need no router call.
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

private theorem image_single {P : Edges V} (f : Sym2 V → Sym2 V) (h : P.card = 1) :
    (P.image f).card = 1 := by obtain ⟨_,rfl⟩ := card_eq_one.mp h; simp

private theorem unrouted_good {A P : Edges V} {Q : Finset V} {p : V} (hP : P ⊆ project (squash Q p) A)
    (hg : Good P) (hn : ¬ (P.card ≠ 1 ∧ Nonempty (Visit p P))) : Good (P.image (orig A Q p)) := by
  by_cases hs : P.card = 1
  · exact Or.inl (image_single _ hs)
  obtain ⟨x,t,hd,hl,hE⟩ := hg.resolve_left hs
  change P = ring (x::t) at hE
  have miss : p ∉ x::t := fun hm => hn ⟨hs,hE ▸ visit_of_mem hd (by simpa using hl) hm⟩
  have eq : P.image (orig A Q p) = P.image id := image_congr (fun e he =>
    orig_fixed _ _ _ (hP he) (fun hp => miss (ring_ends (hE ▸ he) p hp)))
  simpa [eq] using (show Good (P.image id) by simpa using hg)

private theorem Visit.routed {A P pool : Edges V} {Q : Finset V} {p : V} (w : Visit p P)
    (hp : p ∈ Q) (hP : P ⊆ project (squash Q p) A) {l : List V}
    (path : PathIn pool Q (port A Q p w.last) (port A Q p w.first) l) :
    Good (P.image (orig A Q p) ∪ pedges l) := by
  have notP := (List.nodup_cons.mp w.simple).1
  have outside (x) (hx : x ∈ w.tail) : x ∉ Q := by
    obtain ⟨e,he,hm⟩ := ring_incident (List.mem_cons_of_mem p hx)
    exact image_vertex_out A Q p (fun heq => notP (heq ▸ hx)) (hP (w.eq_ring ▸ he)) hm
  have tail_sub : pedges w.tail ⊆ P := fun e he => w.edges.symm ▸ mem_insert_of_mem (mem_insert_of_mem he)
  have eq : (pedges w.tail).image (orig A Q p) = pedges w.tail := by
    apply (image_congr (g := id) _).trans image_id
    exact fun e he => orig_fixed _ _ _ (hP (tail_sub he)) (fun hm => notP (pedges_ends he p hm))
  have lastP : s(p,w.last) ∈ P := (Finset.ext_iff.mp w.edges _).mpr (mem_insert_self ..)
  have firstP : s(p,w.first) ∈ P := (Finset.ext_iff.mp w.edges _).mpr (mem_insert_of_mem (mem_insert_self ..))
  have he₁ := (port_spec A Q p hp (fun he => notP ((congrArg (· ∈ w.tail) he).mp w.last_mem)) (hP lastP)).2
  have he₂ := (port_spec A Q p hp (fun he => notP ((congrArg (· ∈ w.tail) he).mp w.first_mem)) (hP firstP)).2
  have him := congrArg (image (orig A Q p)) w.edges
  rw [him,image_insert,image_insert,he₁,he₂,eq,insert_union,insert_union]
  exact w.splice outside path

/-- The full one-bucket lift. There need be no relationship between the rest
of the graph and `pool`; only router paths *internal to `Q`* are ever used. -/
theorem lift_one {I : Finset ℕ} {F : ℕ → Edges V} {A pool : Edges V} {Q : Finset V} {p : V} {D : ℕ}
    (hp : p ∈ Q) (noInner : ∀ e ∈ A, ¬ Internal Q e)
    (hinj : Set.InjOn (Sym2.map (squash Q p)) A) (router : Router pool Q D)
    (deg : ∀ x ∈ Q, (incident A x).card ≤ D) (parts : Pieces I F (project (squash Q p) A)) :
    ∃ U : Edges V, (∀ e ∈ U, e ∈ pool ∧ Internal Q e) ∧
      ∃ G, Pieces I G (A ∪ U) ∧ Tracks I (squash Q p) A F G := by
  classical
  let π := Sym2.map (squash Q p)
  let o := orig A Q p
  let K (i : ℕ) := (F i).image o
  have inA {i} (hi : i ∈ I) : K i ⊆ A := by
    intro e he; obtain ⟨d,hd,rfl⟩ := mem_image.mp he; exact (back_spec (parts.sub hi hd)).1
  have inK {i} (hi : i ∈ I) {e} (he : e ∈ A) : e ∈ K i ↔ π e ∈ F i := by
    constructor
    · intro hm; obtain ⟨d,hd,rfl⟩ := mem_image.mp hm; exact (congrArg (· ∈ F i) (back_spec (parts.sub hi hd)).2).mpr hd
    · intro hm; exact (back_apply hinj he) ▸ mem_image_of_mem o hm
  have disK : (I : Set ℕ).PairwiseDisjoint K := by
    intro i hi j hj hne; apply disjoint_left.mpr; intro e he he'
    exact disjoint_left.mp (parts.disj hi hj hne) ((inK hi (inA hi he)).mp he) ((inK hj (inA hi he)).mp he')
  have coverK : I.biUnion K = A := by
    apply Subset.antisymm (biUnion_subset.mpr fun _ hi => inA hi)
    intro e he; have h : π e ∈ I.biUnion F := parts.cover ▸ mem_image_of_mem π he
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨i,hi,(inK hi he).mpr hf⟩
  let J := I.filter (fun i => (F i).card ≠ 1 ∧ Nonempty (Visit p (F i)))
  have sub : J ⊆ I := filter_subset ..
  let w (i : ℕ) (h : i ∈ J) : Visit p (F i) := (mem_filter.mp h).2.2.some
  let u (i : ℕ) := if h : i ∈ J then (w i h).last else p
  let v (i : ℕ) := if h : i ∈ J then (w i h).first else p
  let a (i : ℕ) := port A Q p (u i)
  let b (i : ℕ) := port A Q p (v i)
  let l (i : ℕ) := o s(p,u i)
  let r (i : ℕ) := o s(p,v i)
  have stars (i) (hi : i ∈ J) : s(p,u i) ∈ F i ∧ s(p,v i) ∈ F i ∧ u i ≠ p ∧ v i ≠ p ∧ u i ≠ v i := by
    let t := w i hi
    have hm := (List.nodup_cons.mp t.simple).1
    simp only [u,v,dif_pos hi]
    exact ⟨(Finset.ext_iff.mp t.edges _).mpr (mem_insert_self ..), (Finset.ext_iff.mp t.edges _).mpr (mem_insert_of_mem (mem_insert_self ..)),
      fun he => hm ((congrArg (· ∈ t.tail) he).mp t.last_mem), fun he => hm ((congrArg (· ∈ t.tail) he).mp t.first_mem), t.first_ne_last.symm⟩
  have ends (i) (hi : i ∈ J) : (a i ∈ Q ∧ l i = s(a i,u i)) ∧ (b i ∈ Q ∧ r i = s(b i,v i)) := by
    obtain ⟨hu,hv,nu,nv,_⟩ := stars i hi
    exact ⟨port_spec A Q p hp nu (parts.sub (sub hi) hu), port_spec A Q p hp nv (parts.sub (sub hi) hv)⟩
  have cargo (i) (hi : i ∈ J) : l i ∈ K i ∧ r i ∈ K i ∧ l i ≠ r i ∧ a i ∈ l i ∧ b i ∈ r i := by
    obtain ⟨hu,hv,nu,nv,ne⟩ := stars i hi
    obtain ⟨⟨_,el⟩,⟨_,er⟩⟩ := ends i hi
    refine ⟨mem_image_of_mem o hu,mem_image_of_mem o hv,?_,el ▸ Sym2.mem_mk_left ..,er ▸ Sym2.mem_mk_left ..⟩
    intro h
    have e : s(p,u i) = s(p,v i) := (back_spec (parts.sub (sub hi) hu)).2.symm.trans
      ((congrArg π h).trans (back_spec (parts.sub (sub hi) hv)).2)
    rcases Sym2.eq_iff.mp e with h | h
    · exact ne h.2
    · exact nu h.2
  have load (x) (hx : x ∈ Q) := (attachment_load (disK.subset (show (J:Set ℕ) ⊆ I from sub))
    (fun i hi => inA (sub hi)) a b l r cargo x).trans (deg x hx)
  obtain ⟨routes,paths,sep⟩ := router J a b (fun i hi => ⟨(ends i hi).1.1,(ends i hi).2.1⟩) load
  let T (i : ℕ) := if i ∈ J then pedges (routes i) else ∅
  let U := I.biUnion T
  have safe {i e} (he : e ∈ T i) : e ∈ pool ∧ Internal Q e := by
    by_cases h : i ∈ J
    · have hm : e ∈ pedges (routes i) := by simpa [T,h] using he
      have path := paths i h
      exact ⟨path.2.2.2.2 hm,fun x hx => path.2.2.2.1 (List.mem_toFinset.mpr (pedges_ends hm _ hx))⟩
    · simp [T,h] at he
  have cross {i j} (hi : i ∈ I) : Disjoint (K i) (T j) :=
    disjoint_left.mpr fun _ hk ht => noInner _ (inA hi hk) (safe ht).2
  have disT {i j} (hne : i ≠ j) : Disjoint (T i) (T j) := by
    by_cases h : i ∈ J <;> by_cases h' : j ∈ J <;> simp [T,h,h']; exact sep h h' hne
  let G (i : ℕ) := K i ∪ T i
  have single {i} (hs : (F i).card = 1) : (G i).card = 1 := by
    have hn : i ∉ J := fun h => (mem_filter.mp h).2.1 hs
    simpa [G,T,hn,K] using image_single o hs
  refine ⟨U,?_,G,⟨?_,?_,?_⟩,⟨?_,fun _ _ => single⟩⟩
  · intro e he; obtain ⟨_,_,ht⟩ := mem_biUnion.mp he; exact safe ht
  · intro i hi; by_cases hj : i ∈ J
    · have path := paths i hj
      simp only [a,b,u,v,dif_pos hj] at path
      simpa [G,K,T,hj,o] using (w i hj).routed hp (parts.sub hi) path
    · have hn : ¬ ((F i).card ≠ 1 ∧ Nonempty (Visit p (F i))) := fun h => hj (mem_filter.mpr ⟨hi,h⟩)
      simpa [G,K,T,hj,o] using unrouted_good (parts.sub hi) (parts.good i hi) hn
  · intro i hi j hj hne
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨disK hi hj hne,cross hi⟩,
      disjoint_union_right.mpr ⟨(cross hj).symm,disT hne⟩⟩
  · simp only [G,biUnion_union,coverK,U]
  · intro i hi e he; change e ∈ K i ∪ T i ↔ _
    rw [mem_union]; exact (or_iff_left (fun ht => noInner _ he (safe ht).2)).trans (inK hi he)

end
end EG.Lift
