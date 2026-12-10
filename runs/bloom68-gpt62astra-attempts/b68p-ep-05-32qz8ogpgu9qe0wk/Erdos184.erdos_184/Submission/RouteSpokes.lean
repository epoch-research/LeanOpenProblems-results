import Submission.RouteLabels

/-! # A ledger of oriented spokes

Only a tail can spend an edge of its outgoing list. At a level-`k` tail
there is at most one expenditure per class in the suffix starting at `k`.
This count does not depend on the order in which classes are processed.
-/
namespace EG184.Routing
open Finset

variable {l b : ℕ} {s : Scales l b} {m : Marks l} {a : Park l} {d : Batch s}
  {E : ES} {A : Block} {C : ℕ}

abbrev Spokes := Finset (ℕ × ℕ)

structure Listed (m : Marks l) (d : Batch s) (u : ColorIX s) (S : Spokes) : Prop where
  legal : ∀ z ∈ S, z.1 ∈ endsOf (d.cls u) ∧ z.2 ∈ m.out z.1
  tails : Set.InjOn Prod.fst (S : Set (ℕ × ℕ))

lemma Listed.reserved (hm : MarkOK s m E A) (hd : BatchOK s m a d A C)
    {u : ColorIX s} {S : Spokes} (hS : Listed m d u S) : spokeE S ⊆ m.allRes := by
  intro e he
  obtain ⟨⟨x,h⟩,hz,rfl⟩ := mem_image.mp he
  obtain ⟨hx,hh⟩ := hS.legal _ hz
  obtain ⟨k,_,hxk⟩ := mem_biUnion.mp (hd.ends u hx)
  exact mem_biUnion.mpr ⟨k,mem_univ _,(hm.spoke k x hxk h hh).2⟩

private def atTail (S : Spokes) (x : ℕ) : Block :=
  (S.filter fun z => z.1 = x).image Prod.snd

private lemma mem_atTail {S : Spokes} {x h : ℕ} : h ∈ atTail S x ↔ (x,h) ∈ S := by
  constructor
  · intro hh
    obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hh
    obtain ⟨hp,ha⟩ := mem_filter.mp hab
    change a = x at ha; change b = h at he
    simpa only [ha,he] using hp
  · intro hz; exact mem_image.mpr ⟨(x,h),mem_filter.mpr ⟨hz,rfl⟩,rfl⟩

private lemma atTail_le_one {S : Spokes} (hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ))) (x : ℕ) :
    (atTail S x).card ≤ 1 :=
  card_le_one.mpr fun _ ha _ hb => congrArg Prod.snd (hinj (mem_atTail.mp ha) (mem_atTail.mp hb) rfl)

def spent {ι : Type*} (I : Finset ι) (L : ι → Spokes) (x : ℕ) : Block :=
  I.biUnion fun v => atTail (L v) x

def fresh {ι : Type*} (m : Marks l) (I : Finset ι) (L : ι → Spokes) (x : ℕ) : Block :=
  m.out x \ spent I L x

/-- All classes which can possibly use a port of level `k`. -/
private def eligible (s : Scales l b) (k : Fin l) : Finset (ColorIX s) :=
  (Ici k).sigma fun j => (univ : Finset (Fin ((s.p j)^4)))

private lemma mem_eligible {k : Fin l} {u : ColorIX s} : u ∈ eligible s k ↔ k ≤ u.1 := by
  simp [eligible]

private lemma eligible_card (sep : ScaleSep) (hb : 64 ≤ b) (k : Fin l) :
    (eligible s k).card ≤ 2*(s.p k)^4 := by
  simp only [eligible, card_sigma, card_univ, Fintype.card_fin]
  apply Kernel.sum_prices (Ici k) (fun i => (s.p i)^4) _ (fun _ _ hij => cap_halves sep hb hij)
  exact fun _ hj => Nat.pow_le_pow_left (price_anti sep hb (mem_Ici.mp hj)) _

variable {I : Finset (ColorIX s)} {L : ColorIX s → Spokes}

lemma spent_card (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A) (hd : BatchOK s m a d A C)
    (old : ∀ v ∈ I, Listed m d v (L v)) {k : Fin l} {x : ℕ} (hxk : x ∈ m.U k) :
    (spent I L x).card ≤ 2*(s.p k)^4 := by
  let H := I ∩ eligible s k
  have sub : spent I L x ⊆ H.biUnion (fun v => atTail (L v) x) := by
    intro h hh
    obtain ⟨v,hv,hxh⟩ := mem_biUnion.mp hh
    have hx := ((old v hv).legal (x,h) (mem_atTail.mp hxh)).1
    have hkv := owner_le hm hxk (hd.ends v hx)
    exact mem_biUnion.mpr ⟨v,mem_inter.mpr ⟨hv,mem_eligible.mpr hkv⟩,hxh⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ H.card := by
      simpa only [mul_one] using card_biUnion_le_card_mul H (fun v => atTail (L v) x) 1
        (fun v hv => atTail_le_one (old v (mem_inter.mp hv).1).tails x)
    _ ≤ (eligible s k).card := card_le_card inter_subset_right
    _ ≤ _ := eligible_card sep hb k

lemma fresh_avoids (hm : MarkOK s m E A) (hd : BatchOK s m a d A C) {u : ColorIX s}
    {x : ℕ} (hx : x ∈ endsOf (d.cls u)) : Disjoint (fresh m I L x) (footOf (d.cls u)) := by
  obtain ⟨k,hki,hxk⟩ := mem_biUnion.mp (hd.ends u hx)
  apply (hd.avoid u).symm.mono_left
  intro h hh
  exact pool_sub_exc (mem_Iic.mp hki) (hm.spoke k x hxk h (mem_sdiff.mp hh).1).1

private lemma intersection_loss (S T F G : Block) :
    (S ∩ T).card ≤ ((S \ F) ∩ (T \ G)).card + (F.card + G.card) := by
  have he : (S ∩ T) \ (F ∪ G) = (S \ F) ∩ (T \ G) := by ext; simp; tauto
  calc
    _ ≤ ((S ∩ T) \ (F ∪ G)).card + (F ∪ G).card := card_le_card_sdiff_add_card
    _ ≤ _ := by rw [he]; exact Nat.add_le_add_left (card_union_le ..) _

lemma fresh_supply (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A) (hd : BatchOK s m a d A C)
    (old : ∀ v ∈ I, Listed m d v (L v)) {u : ColorIX s} {x y : ℕ}
    (hx : x ∈ endsOf (d.cls u)) (hy : y ∈ endsOf (d.cls u)) (hxy : x ≠ y)
    (hlab : lab m u.1 x = lab m u.1 y) :
    (s.p u.1)^4 + 2 ≤ (fresh m I L x ∩ fresh m I L y).card := by
  obtain ⟨hB,hxB⟩ := lab_spec (hd.ends u hx)
  have hyB : y ∈ lab m u.1 x := hlab ▸ (lab_spec (hd.ends u hy)).2
  obtain ⟨k,hki,hBk⟩ := mem_biUnion.mp hB
  have hle := mem_Iic.mp hki
  have good (v) (hv : v ∈ endsOf (d.cls u)) : v ∉ m.exc k :=
    fun he => disjoint_left.mp (hd.avoid u) (ends_sub_foot _ hv) (exc_mono hle he)
  have supply := hm.supply k _ hBk x hxB y hyB hxy (good x hx) (good y hy)
  have hxloss := spent_card sep hb hm hd old (group_sub hBk hxB)
  have hyloss := spent_card sep hb hm hd old (group_sub hBk hyB)
  have loss := intersection_loss (m.out x) (m.out y) (spent I L x) (spent I L y)
  have cap := Nat.pow_le_pow_left (price_anti (s := s) sep hb hle) 4
  have pos : 0 < (s.p k)^4 := pow_pos (price_pos hb k) _
  unfold fresh; omega

/-- Forgetting the orientation cannot introduce a collision with an old
incoming edge: the two opposite entries cannot both be outgoing entries. -/
lemma fresh_disjoint (hm : MarkOK s m E A) (old : ∀ v ∈ I, Listed m d v (L v))
    {N : Spokes} (hnew : ∀ z ∈ N, z.2 ∈ fresh m I L z.1) {v : ColorIX s} (hv : v ∈ I) :
    Disjoint (spokeE N) (spokeE (L v)) := by
  apply disjoint_left.mpr; intro e he he'
  obtain ⟨⟨x,h⟩,hz,rfl⟩ := mem_image.mp he
  obtain ⟨⟨y,g⟩,hw,eq⟩ := mem_image.mp he'
  have hfree := mem_sdiff.mp (hnew _ hz)
  have hold := ((old v hv).legal _ hw).2
  change s(y,g) = s(x,h) at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hfree.2 (mem_biUnion.mpr ⟨v,hv,mem_atTail.mpr hw⟩)
  · exact hm.directed _ _ hfree.1 hold

end EG184.Routing
