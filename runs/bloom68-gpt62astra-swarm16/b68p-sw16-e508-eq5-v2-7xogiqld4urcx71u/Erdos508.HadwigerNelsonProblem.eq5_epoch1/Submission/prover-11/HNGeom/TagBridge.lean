import Submission.Tangent.AllFive
import Submission.HNGeom.FourShell
import Submission.HNGeom.CompCarrier
import Submission.HNGeom.MeshVotes
import Submission.HNGeom.GridFill
import Submission.HNGeom.TripleAngles
import Submission.HNGeom.RingPacket13

/-! Turning angular chordality, marked components, and the separated-root bound
into a finite tag system on which the square mesh has a parity obstruction. -/
namespace TagBridge
open Set HNCones
noncomputable section

variable {O : Fin 5 → Set ℂ}

def LinkedUnitFree (O : Fin 5 → Set ℂ) : Prop :=
    ∀ {a b : Fin 5}, a ≠ b → ∀ {x y : ℂ}, ‖x-y‖ = 1 → ∀ {Ka Kb : Set ℂ},
      IsPreconnected Ka → IsPreconnected Kb → Ka ⊆ closure (O a) → Kb ⊆ closure (O b) →
      x ∈ Ka → y ∈ Ka → x ∈ Kb → y ∈ Kb → False

private lemma h4 (ho : ∀i, IsOpen (O i)) (hf : ∀i,∀p∈O i,∀q∈O i,‖p-q‖≠1)
    (hd : Dense (⋃i,O i)) (x : ℂ) : (HNFour.P O x).card ≤ 4 := by
  obtain ⟨i,hi⟩ := HN508.AllFive.no_common O ho hf hd x
  have ht := Finset.card_lt_univ_of_notMem (fun h : i∈HNFour.P O x=>hi (HNFour.mem_P.mp h))
  have hlt : (HNFour.P O x).card<5 := by simpa using ht
  omega

private theorem tag_chord {T : Type*} [Fintype T] [DecidableEq T] {K : Set ℂ} (A : Tags T O K)
    (ho : ∀i, IsOpen (O i)) (hf : ∀i,∀p∈O i,∀q∈O i,‖p-q‖≠1)
    (hd : Dense (⋃i,O i)) (hc : ∀p, ∃i, p∈closure (O i)) (x : ℂ) :
    GridFill.NoChordlessFour (A.graph x) (A.active x) := by
  intro a b c d ha hb hc' hd' hac hbd ab bc cd da
  have fc {a : T} (ha' : a∈A.active x) : x∈A.F a := (A.mem_active _ _).mp ha'
  have mem {a : T} (ha' : a∈A.active x) : A.hue a∈HNFour.P O x := HNFour.mem_P.mpr (A.faithful _ (fc ha'))
  have ac : A.hue a≠ A.hue c := fun e=>hac (A.unique (fc ha) (fc hc') e)
  have bd : A.hue b≠ A.hue d := fun e=>hbd (A.unique (fc hb) (fc hd') e)
  have hn : [A.hue a,A.hue b,A.hue c,A.hue d].Nodup := by
    simp [ab.1,ac,da.1.symm,bc.1,bd,cd.1]
  obtain H|H := HNFour.chord ho hf hc x (h4 ho hf hd x) (HNTriple.rare ho hd hf x)
    (mem ha) (mem hb) (mem hc') (mem hd') hn ab.2 bc.2 cd.2 da.2
  · exact Or.inl ⟨ac,H⟩
  · exact Or.inr ⟨bd,H⟩

/-- A compact patch admits tags of restricted diameter with unique center
on each tagged triangle edge, compatible with the local angular graph. -/
theorem exists_vote_data (ho : ∀i, IsOpen (O i)) (hf : ∀i,∀p∈O i,∀q∈O i,‖p-q‖≠1)
    (hd : Dense (⋃i,O i)) (hlink : LinkedUnitFree O) {K : Set ℂ} (hK : IsCompact K) :
    ∃ n : ℕ, ∃ A : Tags (Fin 5 × Fin (n+1)) O K, ∃ D : MeshVotes.Data (Fin 5 × Fin (n+1)),
      (∀ t w, w∈A.F t → dist (D.pos t) w ≤ 3/2) ∧ (∀ x, (A.active x).card ≤ 4) ∧
      (∀ x, GridFill.NoChordlessFour (A.graph x) (A.active x)) ∧
      ∀ x ∈ K, ∀ {a b c}, a∈A.active x → b∈A.active x → c∈A.active x →
        (A.graph x).Adj a b → (A.graph x).Adj b c → (A.graph x).Adj c a → D.Tri x {a,b,c} := by
  classical
  let H : Fin 5 → TwoRings.Hue := fun i=>⟨O i,ho i,fun ⦃p q⦄ hp hq => hf i p hp q hq⟩
  let S := {x ∈ K | ∃ s : Finset (Fin 5), s.card = 3 ∧ TwoRings.Roots.Clique H x s}
  have rare (x : ℂ) : TwoRings.Roots.rare H x := HNTriple.rare ho hd hf x
  have hS : S.Finite := TwoRings.Roots.finite_roots hK (fun x _=>rare x)
  have free (i) : UnitFree (O i) := fun ⦃p q⦄ hp hq => hf i p hp q hq
  obtain ⟨n,A,_,P⟩ := Tags.exists_compCarrier (Qbig:=K) ho free hK Subset.rfl hS (show (1:ℝ)<3/2 by norm_num)
  let T := Fin 5 × Fin (n+1)
  let pos (t : T) : ℂ := if h : (A.F t).Nonempty then h.choose else 0
  have near {t : T} {w} (hw : w∈A.F t) : dist (pos t) w ≤ 3/2 := by
    have hn : (A.F t).Nonempty := ⟨_,hw⟩
    simpa [pos,hn] using (P.dist_lt hn.choose_spec hw).le
  let Tri (x : ℂ) (s : Finset T) : Prop := x∈K ∧ s⊆A.active x ∧
      (s.image A.hue).card = 3 ∧ TwoRings.Roots.Clique H x (s.image A.hue)
  have mark {x s} (h : Tri x s) : x∈S := ⟨h.1,_,h.2.2⟩
  have mem {x s} (h : Tri x s) {t} (ht : t∈s) : x∈A.F t := (A.mem_active _ _).mp (h.2.1 ht)
  have sole {x y s l a b} (hx : Tri x s) (hy : Tri y l) (ab : a≠b)
      (has : a∈s) (hbs : b∈s) (hal : a∈l) (hbl : b∈l) : x=y := by
    by_contra hne
    have hab : A.hue a≠A.hue b := fun eq=>ab (A.unique (mem hx has) (mem hx hbs) eq)
    have hs : ({A.hue a,A.hue b} : Finset (Fin 5)) ⊆ s.image A.hue ∩ l.image A.hue := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_inter]
      exact ⟨⟨Finset.mem_image_of_mem _ has,Finset.mem_image_of_mem _ hal⟩,
        Finset.mem_image_of_mem _ hbs, Finset.mem_image_of_mem _ hbl⟩
    have hsz : 2 ≤ ((s.image A.hue) ∩ (l.image A.hue)).card := by simpa [hab] using Finset.card_le_card hs
    have hge := TwoRings.Roots.triangle_sep (rare x) (rare y) hx.2.2.2 hy.2.2.2 hx.2.2.1 hy.2.2.1 hsz hne
    obtain ⟨Ca,incA,cnA,xa,ya⟩ := P.marked_closure (mark hx) (mark hy) (mem hx has) (mem hy hal)
    obtain ⟨Cb,incB,cnB,xb,yb⟩ := P.marked_closure (mark hx) (mark hy) (mem hx hbs) (mem hy hbl)
    have hle := ComponentTags.dist_le_one (ho (A.hue a))
      (fun p hp q hq=>by simpa [dist_eq_norm] using hf (A.hue a) p hp q hq) cnA incA xa ya
    rw [dist_eq_norm] at hle; rw [norm_sub_rev] at hge
    exact hlink hab (le_antisymm hle hge) cnA cnB incA incB xa ya xb yb
  let D : MeshVotes.Data T := ⟨pos, Tri, (fun h t ht=>by rw [←dist_eq_norm]; exact (near (mem h ht)).trans (by norm_num)),
    (fun h g hn ha hb hc hd'=>sole h g hn ha hb hc hd')⟩
  have hc (z : ℂ) : ∃i, z ∈ closure (O i) := by
    have hh := hd z
    rw [closure_iUnion_of_finite] at hh; exact mem_iUnion.mp hh
  refine ⟨n,A,D,fun _ _ ht=>near ht, fun x => (A.card_active_le x _ (fun _ h=>HNFour.mem_P.mpr h)).trans (h4 ho hf hd x),
    tag_chord A ho hf hd hc,?_⟩
  intro x hx a b c ha hb hc' hab hbc hca
  change Tri x {a,b,c}
  have hN : (A.hue a≠A.hue b) ∧ A.hue a≠A.hue c ∧ A.hue b≠A.hue c := ⟨hab.1,hca.1.symm,hbc.1⟩
  refine ⟨hx, ?_,?_,?_⟩
  · simpa [Finset.insert_subset_iff] using And.intro ha (And.intro hb hc')
  · simp [hN.1,hN.2.1,hN.2.2]
  · intro i hi j hj hn
    simp only [Finset.image_insert,Finset.image_singleton,Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      first | exact False.elim (hn rfl) | exact hab.2 | exact hbc.2 | exact hca.2 |
        exact hab.symm.2 | exact hbc.symm.2 | exact hca.symm.2

end
end TagBridge
#print axioms TagBridge.exists_vote_data
