import Submission.WedgeAddress
import Submission.WedgeRectangle

/-! Local-to-global insertion. All root endpoints are reserved before growing the first batch;
each later batch excludes all labels (including private witnesses) of earlier insertions. -/
namespace E713.Wedge
open Gate Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X}

/-- Remaining witness pool at a single anchor/port incidence. -/
def remain (G : SimpleGraph X) (f : Edge X) (z : X) (W : Finset X) := (nb G f.1 ∩ nb G z) \ W

structure Offer (G : SimpleGraph X) (k : ℕ) (r : Fin 8 → Edge X) (W : Finset X) where
  f : Edge X
  edge : G.Adj f.1 f.2
  fresh : ∀ x ∈ ends f, x ∉ W
  z : Fin 8 ↪ X
  newPort : ∀ l, z l ∉ W
  notAnchor : ∀ l, z l ≠ f.1
  atTest : ∀ l, G.Adj f.2 (z l)
  atLine : ∀ l, G.Adj (r l).2 (z l)
  testPool : ∀ l, extra k ≤ (remain G f (z l) W).card
  linePool : ∀ l, extra k ≤ (remain G (r l) (z l) W).card

def label (f : Edge X) (b : Bool) := if b then f.2 else f.1

omit [Fintype X] in
@[simp] theorem label_mem (f : Edge X) (b : Bool) : label f b ∈ ends f := by cases b <;> simp [ends,label]

private theorem local_of_offer {k} {r : Fin 8 → Edge X} {W : Finset X} (o : Offer G k r W) :
    ∃ e : Slot k ↪ X, Local G k (fun x => label (r x.1) x.2) e ∧ ∀ i, e i ∉ W := by
  let v : Head → X := Sum.elim (label o.f) o.z
  have inj : Function.Injective v := by
    rintro (b|i) (c|j) h
    · cases b <;> cases c <;> simp_all [v,label,o.edge.ne,Ne.symm o.edge.ne]
    · cases b
      · exact False.elim (o.notAnchor j h.symm)
      · exact False.elim ((o.atTest j).ne h)
    · cases c
      · exact False.elim (o.notAnchor i h)
      · exact False.elim ((o.atTest i).ne h.symm)
    · exact congrArg Sum.inr (o.z.injective h)
  let U := univ.map (⟨v,inj⟩ : Head ↪ X)
  have inU (i : Head) : v i ∈ U := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let side (i : Tail k) : Edge X := i.2.elim (fun _ => r i.1) (fun _ => o.f)
  let S (i : Tail k) := remain G (side i) (o.z i.1) W
  have sz (i) : extra k ≤ (S i).card := by rcases i with ⟨l,i|i⟩; exact o.linePool l; exact o.testPool l
  obtain ⟨z,hz⟩ := sdr (fun i : Tail k => S i \ U) (fun i => by
    have h := slot_bound k
    change Fintype.card (Head ⊕ Tail k) ≤ extra k at h
    rw [Fintype.card_sum] at h
    have hu : U.card = Fintype.card Head := by simp [U]
    have hh := card_le_card_sdiff_add_card (s := S i) (t := U); have := sz i; omega)
  let e : Slot k → X := Sum.elim v z
  have ei : Function.Injective e := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (inj h)
    · change v i = z j at h; exact False.elim ((mem_sdiff.mp (hz j)).2 (h ▸ inU i))
    · change z i = v j at h; exact False.elim ((mem_sdiff.mp (hz i)).2 (h.symm ▸ inU j))
    · exact congrArg Sum.inr (z.injective h)
  have adj (i : Tail k) := mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp (hz i)).1).1
  refine ⟨⟨e,ei⟩,⟨o.edge,fun l => (o.atLine l).symm,fun l => (o.atTest l).symm,?_,?_⟩,?_⟩
  · intro l i; exact ⟨mem_nb.mp (adj (l,.inl i)).1,mem_nb.mp (adj (l,.inl i)).2⟩
  · intro l i; exact ⟨mem_nb.mp (adj (l,.inr i)).1,mem_nb.mp (adj (l,.inr i)).2⟩
  · rintro ((b|l)|i)
    · exact o.fresh _ (label_mem _ b)
    · exact o.newPort l
    · exact (mem_sdiff.mp (mem_sdiff.mp (hz i)).1).2

/-- A fixed bound on used labels, including the (deliberately oversized) dummy batches. -/
def reserve (k : ℕ) := 16 + Fintype.card (Batch k) * Fintype.card (Slot k)

theorem embed {P a m k} (A : Pool G P a m) (r : Fin 8 ↪ Edge X) (hr : ∀ i, r i ∈ A.F)
    (step : ∀ W, W.card ≤ reserve k → Nonempty (Offer G k r W)) : graph k ⊑ G := by
  let root (x : Fin 8 × Bool) := label (r x.1) x.2
  have eri : Function.Injective root := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    change label (r i) b = label (r j) c at e
    have he : i=j := r.injective (A.coord (hr i) (hr j) (fun hd => Finset.disjoint_left.mp hd (label_mem _ b) (e ▸ label_mem _ c)))
    subst j; have ed := (mem_dirs.mp (A.ok (hr i))).ne
    cases b <;> cases c <;> simp_all [label,Ne.symm ed]
  let R := univ.map (⟨root,eri⟩ : Fin 8 × Bool ↪ X)
  have hR : R.card = 16 := by simp [R]
  have rb (i) : root i ∈ R := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let b := Fintype.card (Slot k)
  let good (V : Finset X) := ∃ e : Slot k ↪ X, V = univ.map e ∧ Disjoint V R ∧ Local G k root e
  obtain ⟨V,hV,hd⟩ := blocks (I := Batch k) (fun _ => good) b (by
    intro _ W hW; obtain ⟨o⟩ := step (R ∪ W) (by unfold reserve; dsimp [b] at hW; have := card_union_le R W; omega)
    obtain ⟨e,loc,fr⟩ := local_of_offer o
    refine ⟨univ.map e,by simp [b],?_,e,rfl,?_,loc⟩
    · apply Finset.disjoint_left.mpr; intro z hz hw; obtain ⟨i,_,rfl⟩ := mem_map.mp hz; exact fr i (mem_union_right _ hw)
    · apply Finset.disjoint_left.mpr; intro z hz hw; obtain ⟨i,_,rfl⟩ := mem_map.mp hz; exact fr i (mem_union_left _ hw))
    (Fintype.card_pos_iff.mpr ⟨.inl (.inl false)⟩)
  choose e he dis loc using hV
  have vm (j i) : e j i ∈ V j := he j ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let eval : Addr k → X := Sum.elim root (fun x => e x.1 x.2)
  have ei : Function.Injective eval := by
    rintro (i|⟨j,i⟩) (i'|⟨j',i'⟩) eq
    · exact congrArg Sum.inl (eri eq)
    · change root i = e j' i' at eq; exact False.elim (Finset.disjoint_left.mp (dis j') (vm _ _) (eq ▸ rb i))
    · change e j i = root i' at eq; exact False.elim (Finset.disjoint_left.mp (dis j) (vm _ _) (eq.symm ▸ rb i'))
    · change e j i = e j' i' at eq
      obtain rfl : j=j' := by by_contra ne; exact Finset.disjoint_left.mp (hd j j' ne) (vm j i) (eq ▸ vm j' i')
      exact congrArg Sum.inr (Prod.ext rfl ((e j).injective eq))
  exact copy_of_address ⟨eval,ei⟩ (fun l => mem_dirs.mp (A.ok (hr l))) loc

/-- Endpoint deletions cost just one candidate per previously used endpoint. -/
theorem Pool.endsHit {P a m} (A : Pool G P a m) (W : Finset X) : (hits A.F ends W).card ≤ W.card := by
  apply (card_hits (D := 1) ?_).trans (by simp)
  intro x _; apply card_le_one_iff.mpr
  intro f g hf hg; obtain ⟨hf,hx⟩ := mem_filter.mp hf; obtain ⟨hg,hx'⟩ := mem_filter.mp hg
  exact A.coord hf hg fun d => Finset.disjoint_left.mp d hx hx'

/-- Package a surviving clean star as a new insertion. -/
theorem offerOfShared {P a m k} (A : Pool G P a m) {r : Fin 8 → Edge X} {f W} (hf : f ∈ A.F)
    (fresh : ∀ x ∈ ends f, x ∉ W) (z : Fin 8 ↪ X) (hz : ∀ i, z i ∈ shared G P f (r i))
    (newPort : ∀ i, z i ∉ W) (ht : ∀ i, extra k ≤ (remain G f (z i) W).card)
    (hl : ∀ i, extra k ≤ (remain G (r i) (z i) W).card) : Nonempty (Offer G k r W) :=
  ⟨⟨f,mem_dirs.mp (A.ok hf),fresh,z,newPort,fun i => (mem_ports.mp (shared_spec (hz i)).2.1).2.1,
    fun i => (mem_ports.mp (shared_spec (hz i)).2.1).1,fun i => (mem_ports.mp (shared_spec (hz i)).2.2).1,ht,hl⟩⟩

end
end E713.Wedge
