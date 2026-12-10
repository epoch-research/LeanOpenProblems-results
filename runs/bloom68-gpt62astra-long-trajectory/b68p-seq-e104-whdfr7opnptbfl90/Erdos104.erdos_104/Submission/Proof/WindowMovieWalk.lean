import Submission.Proof.WindowMovieContact

/-! Finite event induction. The same incoming state is retained for all
marks at a time. The proof inserts just two probes for a seam and uses the
open slab invariant out to the next probe, without billing slab length. -/
namespace Research104.WindowMovie
noncomputable section
open Finset FiberSweep FiberSweep.Polar Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxRecDepth 3000
variable {A : Type*} [Fintype A]

private def Ready (N : ℝ → Finset (A×A)) (a : ℝ) (w : List A) := w.Nodup ∧ (∀ i,i∈w) ∧ N a⊆edges w

private theorem walk (lo hi : ℝ) (N : ℝ → Finset (A×A)) (E : Finset ℝ) (capture : ℝ → List A → Prop)
    (cost : ℝ → ℝ) (p : ℝ)
    (flat : ∀ a b, Set.Icc a b ⊆ Set.Ioo lo hi → a≤b → (∀ z∈Set.Icc a b,z∉E) → N a=N b)
    (localMove : ∀ z∈E, z∈Set.Ioo lo hi → ∃ U ∈ 𝓝 z, ∀ a∈U, a∉E → ∀ b∈U, b∉E →
      ∀ w, Ready N a w → ∀ m : Movie A w, ∃ (v : List A) (out : Movie A v), Ready N b v ∧
        m.states ⊆ out.states ∧ out.budget p ≤ m.budget p+cost z ∧ ∃ u∈out.states,capture z u)
    (S : Finset ℝ) (a b : ℝ) (ord : a≤b) (inside : Set.Icc a b⊆Ioo lo hi) (na : a∉E) (nb : b∉E)
    (events : ∀ z, z∈S ↔ z∈E ∧ z∈Set.Icc a b) (w : List A) (ready : Ready N a w) (m : Movie A w) :
    ∃ (v : List A) (out : Movie A v), Ready N b v ∧ m.states⊆out.states ∧ out.budget p ≤ m.budget p+∑ z∈S,cost z ∧
      ∀ z∈S, ∃ u∈out.states,capture z u := by
  induction S using Finset.induction_on_max generalizing a b w with
  | empty =>
    have eq := flat a b inside ord fun z hz he ↦ (Finset.notMem_empty z) ((events z).mpr ⟨he,hz⟩)
    exact ⟨w,m,⟨ready.1,ready.2.1,eq ▸ ready.2.2⟩,Finset.Subset.rfl,by simp,by simp⟩
  | insert z S hz ih =>
    have Z := (events z).mp (mem_insert_self ..)
    have az := Z.2.1.lt_of_ne (fun e ↦ na (e ▸ Z.1)); have zb := Z.2.2.lt_of_ne (fun e ↦ nb (e ▸ Z.1))
    obtain ⟨U,nu,move⟩ := localMove z Z.1 (inside Z.2)
    have near : ∀ᶠ s in 𝓝 z,s∈U := nu
    have before : ∀ᶠ x in 𝓝 z, ∀ v∈S, v<x := by
      have h := eventually_all.mpr (fun v : S ↦ eventually_gt_nhds (hz v.val v.property))
      exact h.mono fun x h v hv ↦ h ⟨v,hv⟩
    obtain ⟨l,hl,alm,lz,prev⟩ := (show ∃ l : ℝ, l∈U ∧ a<l ∧ l<z ∧ ∀ v∈S,v<l from by
      obtain ⟨l,⟨h,m,n⟩,b⟩ := ((near.and ((eventually_gt_nhds az).and before)).filter_mono (nhdsWithin_le_nhds : 𝓝[<] z ≤ 𝓝 z) |>.and self_mem_nhdsWithin).exists
      exact ⟨l,h,m,b,n⟩)
    obtain ⟨r,⟨hr,rb⟩,zr⟩ := (((near.and (eventually_lt_nhds zb)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] z ≤ 𝓝 z)).and self_mem_nhdsWithin).exists
    have valid {x} (ax : a≤x) (xb : x≤b) (he : x∈E) := (events x).mpr ⟨he,ax,xb⟩
    have nr {x} (zx : z<x) (xb : x≤b) : x∉E := by
      intro he; rcases mem_insert.mp (valid (az.trans zx).le xb he) with e|h; exact zx.ne' e; exact (hz x h).asymm zx
    have nl : l∉E := by
      intro he; rcases mem_insert.mp (valid alm.le (lz.trans zb).le he) with e|h; exact lz.ne e; exact (prev l h).false
    have old (x) : x∈S ↔ x∈E ∧ x∈Set.Icc a l := by
      constructor
      · intro h; have g := (events x).mp (mem_insert_of_mem h); exact ⟨g.1,g.2.1,(prev x h).le⟩
      · rintro ⟨h,ax,xl⟩; exact (mem_insert.mp (valid ax (xl.trans (lz.trans zb).le) h)).resolve_left (xl.trans_lt lz).ne
    obtain ⟨u,mid,hU,states,bd,cap⟩ := ih a l alm.le (fun x hx ↦ inside ⟨hx.1,hx.2.trans (lz.trans zb).le⟩) na nl old w ready m
    obtain ⟨v,out,hV,more,bill,saved⟩ := move l hl nl r hr (nr zr rb.le) u hU mid
    have eq := flat r b (fun x hx ↦ inside ⟨(az.trans zr).le.trans hx.1,hx.2⟩) rb.le fun x hx ↦ nr (zr.trans_le hx.1) hx.2
    refine ⟨v,out,⟨hV.1,hV.2.1,eq ▸ hV.2.2⟩,states.trans more,?_,?_⟩
    · rw [sum_insert (fun h ↦ (hz z h).false)]; linarith
    · intro x hx; rcases mem_insert.mp hx with rfl|h; exact saved
      obtain ⟨u,hh,k⟩ := cap x h; exact ⟨u,more hh,k⟩

/-- A fixed signed roster of lifted sections on one open interval. `issuesAt`
counts all relevant force locations at this base, not just its projection. -/
structure Strip (A : Type*) [Fintype A] where
  lo : ℝ
  hi : ℝ
  ord : lo<hi
  base : ℝ → ℝ×ℝ
  y : A → ℝ → ℝ×ℝ
  cb : Continuous base
  cy : ∀ i,Continuous (y i)
  F : P4
  l : ℝ
  r : ℝ
  R : ℝ
  pool : Finset Point
  marks : Finset ℝ
  events : Finset ℝ
  within : ∀ z∈events,z∈Set.Ioo lo hi
  mark_event : marks⊆events
  distinct : ∀ z∈Set.Ioo lo hi,z∉events → Function.Injective (y · z)
  rt : ∀ z∈Set.Ioo lo hi, ∀ i,eval (frame (base z) (y i z).1 (y i z).2) F=0
  pos : ∀ z∈Set.Ioo lo hi, ∀ i,0<eval (frame (base z) (y i z).1 (y i z).2) (pderiv 3 F)
  cover : ∀ z∈Set.Ioo lo hi, ∀ u v,issues F l r (frame (base z) u v) → frame (base z) u v∈pool
  quart : ∀ z∈Set.Ioo lo hi, ∀ u v,eval (frame (base z) u v) F=0 → ¬(eval (frame (base z) u v) (jet 1 F)=0 ∧ eval (frame (base z) u v) (jet 2 F)=0 ∧ eval (frame (base z) u v) (jet 3 F)=0)
  box : ∀ z∈Set.Ioo lo hi, ∀ i j, ∀ u∈Set.Icc (y i z).1 (y j z).1, ∀ v, eval (frame (base z) u v) F=0 → v∈Set.Icc (-R) R
  seam : ∀ z∈Set.Ioo lo hi, (∃ u v,issues F l r (frame (base z) u v)) → z∈events ∧ z∉marks ∧ Function.Injective (y · z)

namespace Strip
variable (V : Strip A)
def N (z : ℝ) := arcs V.F (V.base z) (V.y · z)
def toll (p z : ℝ) := (pairSet (V.y · z)).card*(3*p)+36*((V.pool.filter fun x ↦ (x 0,x 1)=V.base z).card:ℝ)/p

/-- An entire regular slab has the same immediate-neighbor set. Only links
within the same row entail a horizontal-order comparison. -/
theorem slab {a b : ℝ} (hab : Set.Icc a b⊆Ioo V.lo V.hi) (ord : a≤b) (clean : ∀ z∈Set.Icc a b,z∉V.events) : V.N a=V.N b := by
  let J := Set.Icc a b
  have adj (i j : A) (dif : i≠j) (s t) (hs : s∈J) (ht : t∈J) := slab_link V.F V.base (V.y i) (V.y j) V.cb (V.cy _) (V.cy _) isPreconnected_Icc V.l V.r V.R
    (fun z hz ↦ V.rt z (hab hz) i) (fun z hz ↦ V.rt z (hab hz) j) (fun z hz ↦ V.pos z (hab hz) i) (fun z hz ↦ V.pos z (hab hz) j)
    (fun z hz ↦ (V.distinct z (hab hz) (clean z hz)).ne dif) (fun z hz u v e ↦ clean z hz (V.seam z (hab hz) ⟨u,v,e⟩).1)
    (fun z hz ↦ V.box z (hab hz) i j) hs ht
  have cmp (i j : A) (s t) (hs : s∈J) (ht : t∈J) : Linked V.F (V.base s) (V.y i s) (V.y j s) →
      Linked V.F (V.base t) (V.y i t) (V.y j t) ∧ ((V.y i s).1<(V.y j s).1 ↔ (V.y i t).1<(V.y j t).1) := by
    intro L; by_cases eq : i=j
    · subst j; exact ⟨linked_of_eq (V.rt _ (hab ht) _) (V.pos _ (hab ht) _),by simp⟩
    have f := adj i j eq s t hs ht; have g := adj j i (Ne.symm eq) s t hs ht
    have lt {u} (hu : u∈J) {i j : A} (ne : i≠j) (k : Link V.F (V.base u) (V.y i u) (V.y j u)) : (V.y i u).1<(V.y j u).1 :=
      k.ordered.lt_of_ne (fun e ↦ ne (V.distinct u (hab hu) (clean u hu) ((show Linked _ _ _ _ from Or.inl ⟨k⟩).same_height e)))
    rcases L with k|k
    · exact ⟨Or.inl (f.mp k),iff_of_true (lt hs eq k.some) (lt ht eq (f.mp k).some)⟩
    · exact ⟨Or.inr (g.mp k),iff_of_false (lt hs (Ne.symm eq) k.some).not_gt (lt ht (Ne.symm eq) (g.mp k).some).not_gt⟩
  have transfer {s t} (hs : s∈J) (ht : t∈J) : V.N s ⊆ V.N t := by
    rintro ⟨i,j⟩ h; obtain ⟨l,less,no⟩ := (arc_test (V.distinct _ (hab hs) (clean _ hs)) i j).mp h
    have c := cmp i j s t hs ht l
    refine (arc_test (V.distinct _ (hab ht) (clean _ ht)) i j).mpr ⟨c.1,c.2.mp less,?_⟩
    intro k lk mid; have old := cmp i k t s ht hs lk
    exact no k old.1 ⟨old.2.mp mid.1,(cmp k j t s ht hs (lk.symm.trans c.1)).2.mp mid.2⟩
  exact Subset.antisymm (transfer (left_mem_Icc.mpr ord) (right_mem_Icc.mpr ord)) (transfer (right_mem_Icc.mpr ord) (left_mem_Icc.mpr ord))

private theorem start_word (t) (ht : t∈Set.Ioo V.lo V.hi) (ne : t∉V.events) : ∃ w, Ready V.N t w := by
  obtain ⟨R,nd,all,eq⟩ := actual_rows V.F (V.base t) (V.y · t) (V.distinct t ht ne) (V.rt t ht) (V.pos t ht)
  refine ⟨R.flatten,nd,all,?_⟩; change arcs .. ⊆ _; rw [←eq]
  rintro ⟨i,j⟩ he; obtain ⟨r,hr,h⟩ := mem_biUnion.mp he
  obtain ⟨l,k,er⟩ := List.append_of_mem (List.mem_toFinset.mp hr)
  apply (edge_iff ..).mpr; apply ((edge_iff ..).mp h).trans
  exact ⟨l.flatten,k.flatten,by simp [er]⟩

/-- The fixed-roster movie from the polynomials (not a supplied sequence of
states). The sum charges pair participations and actual issue locations;
the latter are divided by the sampling rate. -/
theorem movie {p : ℝ} (hp : 0<p) : ∃ (w : List A) (m : Movie A w),
    m.budget p ≤ Fintype.card A + ∑ z∈V.events,V.toll p z ∧
    ∀ z∈V.marks, ∃ u∈m.states, Captured (V.y · z) u := by
  obtain ⟨c,hc,ch⟩ := exists_between V.ord
  let S := insert c V.events; have non : S.Nonempty := insert_nonempty ..
  have inner (x) (hx : x∈S) : x∈Set.Ioo V.lo V.hi := (mem_insert.mp hx).elim (fun e ↦ e ▸ ⟨hc,ch⟩) (V.within _)
  obtain ⟨a,la,aa⟩ := exists_between (inner _ (min'_mem S non)).1
  obtain ⟨b,bb,bh⟩ := exists_between (inner _ (max'_mem S non)).2
  have ab : a<b := aa.trans_le ((min'_le S _ (max'_mem S non)).trans bb.le)
  have sides {z} (hz : z∈S) := And.intro (aa.trans_le (min'_le S z hz)) ((le_max' S _ hz).trans_lt bb)
  have sa : a∉V.events := fun e ↦ (sides (Finset.mem_insert_of_mem e)).1.false
  have sb : b∉V.events := fun e ↦ (sides (Finset.mem_insert_of_mem e)).2.false
  have inside : Set.Icc a b⊆Set.Ioo V.lo V.hi := fun _ h ↦ ⟨la.trans_le h.1,h.2.trans_lt bh⟩
  obtain ⟨w,ready⟩ := V.start_word a (inside (left_mem_Icc.mpr ab.le)) sa
  let need (z : ℝ) (u : List A) := z∈V.marks → Captured (V.y · z) u
  have ev (x) : x∈V.events ↔ x∈V.events ∧ x∈Set.Icc a b := ⟨fun h ↦ ⟨h,(sides (Finset.mem_insert_of_mem h)).1.le,(sides (Finset.mem_insert_of_mem h)).2.le⟩,And.left⟩
  have step (z) (_ : z∈V.events) (hz : z∈Set.Ioo V.lo V.hi) : ∃ U∈𝓝 z, ∀ s∈U,s∉V.events → ∀ t∈U,t∉V.events →
      ∀ u, Ready V.N s u → ∀ m : Movie A u, ∃ (v : List A) (out : Movie A v), Ready V.N t v ∧
      m.states⊆out.states ∧ out.budget p ≤ m.budget p+V.toll p z ∧ ∃ u∈out.states,need z u := by
    have near := isOpen_Ioo.mem_nhds hz
    have rt := Filter.mem_of_superset near (fun x hx ↦ V.rt x hx)
    have box := Filter.mem_of_superset near (fun x hx ↦ V.box x hx)
    by_cases issue : ∃ x y, issues V.F V.l V.r (frame (V.base z) x y)
    · obtain ⟨_,nom,inj⟩ := V.seam z hz issue
      obtain ⟨U,hU,use⟩ := seam_script V.F V.base V.y V.cb V.cy z inj (V.pos z hz) rt V.l V.r V.R V.pool (V.cover z hz) (V.quart z hz) box
      refine ⟨U,hU,?_⟩; intro s hs _ t ht _ u ok m
      obtain ⟨v,out,perm,adj,st,i,j,k,bill⟩ := use t ht s hs u ok.1 ok.2.1 ok.2.2 m
      refine ⟨v,out,⟨perm.nodup_iff.mpr ok.1,fun a ↦ perm.mem_iff.mpr (ok.2.1 a),adj⟩,st,?_,v,out.current,fun h ↦ (nom h).elim⟩
      rw [Movie.budget_stats,Movie.budget_stats,i,j,k]; dsimp only [toll]
      have bound := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr bill) hp.le
      push_cast at bound; rw [add_div] at bound
      linarith [mul_nonneg (Nat.cast_nonneg (pairSet (V.y · z)).card (α := ℝ)) (show 0≤3*p by positivity)]
    · push Not at issue
      have near' := contact_classes V.F V.base V.y V.cb V.cy z (V.pos z hz) rt V.l V.r V.R issue box
      refine ⟨_,Filter.inter_mem near near',?_⟩
      intro s ⟨hs,cs⟩ ns t ⟨ht,ct⟩ nt u ok m
      obtain ⟨capt,v,out,nd,all,adj,st,bill⟩ := contact_step V.F (V.base z) (V.base s) (V.base t) (V.y · z) (V.y · s) (V.y · t)
        (V.distinct s hs ns) (V.distinct t ht nt) (V.rt z hz) (V.pos z hz) cs ct u ok.1 ok.2.1 ok.2.2 hp.le m
      have nn : 0≤36*((V.pool.filter fun x ↦ (x 0,x 1)=V.base z).card:ℝ)/p := div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hp.le
      exact ⟨v,out,⟨nd,all,adj⟩,st,bill.trans (add_le_add_right (le_add_of_nonneg_right nn) _),u,st m.current,fun _ ↦ capt⟩
  obtain ⟨v,out,_,_,bill,cap⟩ := walk V.lo V.hi V.N V.events need (V.toll p) p (fun _ _ ↦ V.slab) step V.events a b ab.le inside sa sb ev w ready (.start w)
  have cnt : w.length=Fintype.card A := by
    rw [←List.toFinset_card_of_nodup ready.1,Finset.eq_univ_of_forall (fun i ↦ List.mem_toFinset.mpr (ready.2.1 i)),card_univ]
  refine ⟨v,out,by simpa [Movie.budget,cnt] using bill,?_⟩
  intro z hz; obtain ⟨u,hu,g⟩ := cap z (V.mark_event hz); exact ⟨u,hu,g hz⟩

end Strip
end
end Research104.WindowMovie
