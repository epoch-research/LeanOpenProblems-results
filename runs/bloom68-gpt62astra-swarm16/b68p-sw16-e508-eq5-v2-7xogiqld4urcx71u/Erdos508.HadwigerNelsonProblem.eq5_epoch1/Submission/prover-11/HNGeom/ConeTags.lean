import Submission.HNGeom.ConeConnect

namespace HNCones
open Set Filter
open scoped Topology

/-- Compact component labels. All tags may be totalized (including empty
carriers). No regularity of the map selecting a tag is needed. -/
structure Tags {ι : Type*} (T : Type*) (O : ι → Set ℂ) (Q : Set ℂ) where
  hue : T → ι
  F : T → Set ℂ
  closed : ∀ t, IsClosed (F t)
  faithful : ∀ t, F t ⊆ closure (O (hue t))
  cover : ∀ z ∈ Q, ∀ i, z ∈ closure (O i) → ∃ t, hue t = i ∧ z ∈ F t
  unique : ∀ ⦃z t s⦄, z ∈ F t → z ∈ F s → hue t = hue s → t=s

namespace Tags
variable {ι T : Type*} [Fintype ι] [Fintype T] {O : ι → Set ℂ} {Q : Set ℂ}

structure Chart (A : Tags T O Q) (x : ℂ) where
  U : Set ℂ
  opn : IsOpen U
  ctr : x∈U
  carries : ∀ t, (U ∩ A.F t).Nonempty → x∈A.F t
  rem : ∀ a b, ¬Compatible O x a b → RemovableIn U (closure (O a) ∩ closure (O b))

theorem exists_chart (A : Tags T O Q) (hO : ∀ i, IsOpen (O i)) (hfree : ∀ i, UnitFree (O i))
    (hc : ∀ z : ℂ, ∃ i, z∈closure (O i)) (x : ℂ) : Nonempty (Chart A x) := by
  classical
  obtain ⟨V,ho,hx,hrem⟩ := exists_removal_chart hO hfree hc x
  let B := (⋃ t ∈ {t | x∉A.F t}, A.F t)ᶜ
  have hB : IsOpen B := ((Set.toFinite _).isClosed_biUnion (fun i _ => A.closed i)).isOpen_compl
  have hxB : x∈B := by rintro H; obtain ⟨t,ht,hm⟩ := mem_iUnion₂.mp H; exact ht hm
  refine ⟨⟨V ∩ B,ho.inter hB,⟨hx,hxB⟩, ?_,fun a b h => (hrem a b h).mono inter_subset_left⟩⟩
  intro t ht
  by_contra hx'
  obtain ⟨p,hp,hp'⟩ := ht
  exact hp.2 (mem_iUnion₂.mpr ⟨t,hx',hp'⟩)

def HueGraph (O : ι → Set ℂ) (x : ℂ) : SimpleGraph ι where
  Adj i j := i≠j ∧ Compatible O x i j
  symm := ⟨fun _ _ ⟨hij,h⟩ => ⟨hij.symm, fun u hu => (h u hu).imp fun k hk => ⟨hk.2.1,hk.1,hk.2.2⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def graph (A : Tags T O Q) (x : ℂ) : SimpleGraph T := (HueGraph O x).comap A.hue

noncomputable def active (A : Tags T O Q) (x : ℂ) : Finset T := by
  classical exact Finset.univ.filter fun t => x∈A.F t
@[simp] lemma mem_active (A : Tags T O Q) (x : ℂ) (t : T) : t ∈ A.active x ↔ x∈A.F t := by
  classical simp [active]

lemma card_active_le (A : Tags T O Q) (x : ℂ) (C : Finset ι)
    (h : ∀ i, x∈closure (O i) → i∈C) : (A.active x).card ≤ C.card :=
  Finset.card_le_card_of_injOn A.hue (fun t ht => h _ (A.faithful _ ((A.mem_active _ _).mp ht)))
    (fun t ht s hs H => A.unique ((A.mem_active _ _).mp ht) ((A.mem_active _ _).mp hs) H)

/-- A common edge ball uses a list of tags, every tag visible on that ball;
each step belongs to both face graphs (or is constant). -/
theorem edgePath (A : Tags T O Q) (hO : ∀ i, IsOpen (O i))
    (hsep : ∀ i j, i≠j → Disjoint (O i) (O j)) (hc : ∀ z : ℂ, ∃ i, z∈closure (O i))
    {x y : ℂ} (V : Chart A x) (Y : Chart A y) {W : Set ℂ}
    (ho : IsOpen W) (hp : IsPreconnected W) (hQ : W ⊆ Q) (hV : W ⊆ V.U) (hY : W ⊆ Y.U)
    {a b : T} (ha : (W ∩ A.F a).Nonempty) (hb : (W ∩ A.F b).Nonempty) :
    ∃ l : List T, (∀ k ∈ l, (W ∩ A.F k).Nonempty) ∧
      (a :: l ++ [b]).IsChain (fun t s => t=s ∨ (A.graph x).Adj t s ∧ (A.graph y).Adj t s) := by
  classical
  let g i j := i ≠ j ∧ Compatible O x i j ∧ Compatible O y i j
  have rem : ∀ i j, i≠j → ¬g i j → RemovableIn W (closure (O i) ∩ closure (O j)) := by
    intro i j hij h
    by_cases h1 : Compatible O x i j
    · exact (Y.rem i j (fun h2 => h ⟨hij,h1,h2⟩)).mono hY
    · exact (V.rem i j h1).mono hV
  have wAct {t : T} (ht : (W ∩ A.F t).Nonempty) : (W ∩ O (A.hue t)).Nonempty := by
    obtain ⟨z,hzw,hzt⟩ := ht
    exact mem_closure_iff.mp (A.faithful _ hzt) W ho hzw
  have path := labelPath ho hp hO hsep (fun z _ => mem_iUnion.mpr (hc z)) rem (wAct ha) (wAct hb)
  let Act (i : ι) := (W ∩ O i).Nonempty
  have pick (i : ι) (hi : Act i) : ∃ t, A.hue t=i ∧ (W ∩ A.F t).Nonempty := by
    obtain ⟨z,hzw,hzi⟩ := hi
    obtain ⟨t,h1,h2⟩ := A.cover z (hQ hzw) i (subset_closure hzi)
    exact ⟨t,h1,z,hzw,h2⟩
  let f (i : ι) : T := if hi : Act i then (pick i hi).choose else a
  have hf {i : ι} (hi : Act i) : A.hue (f i)=i ∧ (W ∩ A.F (f i)).Nonempty := by
    simpa only [f,dif_pos hi] using (pick i hi).choose_spec
  have hcarr {t : T} (ht : (W ∩ A.F t).Nonempty) : x∈A.F t :=
    V.carries t (ht.mono <| inter_subset_inter_left _ hV)
  have recover {t : T} (ht : (W ∩ A.F t).Nonempty) : f (A.hue t) = t :=
    A.unique (hcarr (hf (wAct ht)).2) (hcarr ht) (hf (wAct ht)).1
  let R (t s : T) := (W∩A.F t).Nonempty ∧ (W∩A.F s).Nonempty ∧ (A.graph x).Adj t s ∧ (A.graph y).Adj t s
  have mapped : Relation.ReflTransGen R (f (A.hue a)) (f (A.hue b)) := by
    refine Relation.ReflTransGen.lift f ?_ _ _ path
    intro i j hij
    obtain ⟨⟨hn,hx,hy⟩,hi,hj⟩ := hij
    refine ⟨(hf hi).2,(hf hj).2, ?_⟩
    change (A.hue (f i) ≠ A.hue (f j) ∧ Compatible O x (A.hue (f i)) (A.hue (f j))) ∧
      (A.hue (f i) ≠ A.hue (f j) ∧ Compatible O y (A.hue (f i)) (A.hue (f j)))
    rw [(hf hi).1,(hf hj).1]; exact ⟨⟨hn,hx⟩,hn,hy⟩
  rw [recover ha,recover hb] at mapped
  have hlist {u v : T} (h : Relation.ReflTransGen R u v) :
      ∃ l : List T, (∀ k ∈ l, (W ∩ A.F k).Nonempty) ∧
         (u :: l ++ [v]).IsChain (fun t s => t=s ∨ (A.graph x).Adj t s ∧ (A.graph y).Adj t s) := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], by simp, by simp⟩
    | @head t v htv hp' ih =>
      obtain ⟨l,hl,hpath⟩ := ih
      exact ⟨v::l, fun i hi => (List.mem_cons.mp hi).elim (fun e => e ▸ htv.2.1) (hl _),
        List.isChain_cons_cons.mpr ⟨Or.inr htv.2.2,hpath⟩⟩
  exact hlist mapped

end Tags
end HNCones
#print axioms HNCones.Tags.edgePath
