import Submission.MarkVisits104

/-! # Clean packet extraction inside the true overfull visits

Irrespective of the number of hubs in a box, the box as a whole contains at
most `2*k²` sites. An overfull single visit inside it gives a packet of nine
specified true sites at *one* hub, with no repeated source, target or shift.
We retain one pair of ordered local slot signatures on a large set of boxes.
-/

noncomputable section
open Finset Function
namespace Erdos104.TruePackets
open CleanTwin
attribute [local instance] Classical.propDecidable

/-- The packet selected inside a specified box at a specified original hub. -/
structure LocalPacket (m : Marks) (S : Finset Plane) (dx dy : Plane → Addr) (u : Box) (p : Plane) where
  site : Fin 9 ↪ Plane
  mem : ∀ i, site i ∈ S
  cell : ∀ i, box m dx dy (site i) = u
  hub : ∀ i, m.c (site i) = p
  away : ∀ i, m.a (site i) ≠ m.twin p ∧ m.b (site i) ≠ m.twin p
  source_inj : Injective (fun i => m.a (site i))
  target_inj : Injective (fun i => m.b (site i))
  shift_inj : Injective (fun i => m.b (site i) - m.a (site i))

/-- Four possible cosites are discarded *within this visit*. The remaining
`>64` marks suffice for the genuine three-colour `Marks.packet`. -/
theorem packet_in_visit (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    (dx dy : Plane → Addr) (u : Box) (p : Plane)
    (heavy : 68 < (S.filter (fun q => visit m dx dy q = (u,p))).card) :
    Nonempty (LocalPacket m S dx dy u p) := by
  classical
  let t := S.filter (fun q => visit m dx dy q = (u,p))
  have tS : t ⊆ S := filter_subset ..
  have hub (q) (h : q ∈ t) : m.c q = p := congrArg Prod.snd (mem_filter.mp h).2
  have cell (q) (h : q ∈ t) : box m dx dy q = u := congrArg Prod.fst (mem_filter.mp h).2
  let w := offTwin m t
  have wt : w ⊆ t := filter_subset ..
  have wS := wt.trans tS
  have large : 64 < w.card := by
    have h := offTwin_card (tS.trans hS) hub
    change t.card ≤ w.card + 4 at h
    change 68 < t.card at heavy
    omega
  obtain ⟨T,Tw,h9,ha,hb,hd⟩ := m.packet (wS.trans hS) (fun q h => hub q (wt h))
    (fun q h => hub q (wt h) ▸ (proper q (wS h)).1) (fun q h => hub q (wt h) ▸ (proper q (wS h)).2)
    (fun q h => clean q (wS h)) 9 (Or.inl large)
  let e := (T.equivFinOfCardEq h9).symm
  let q : Fin 9 ↪ Plane := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hq (i) : q i ∈ T := (e i).property
  refine ⟨⟨q, fun i => wS (Tw (hq i)), fun i => cell _ (wt (Tw (hq i))),
    fun i => hub _ (wt (Tw (hq i))), ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact hub _ (wt (Tw (hq i))) ▸ (mem_offTwin.mp (Tw (hq i))).2
  · intro i j he; exact q.injective (ha (hq i) (hq j) he)
  · intro i j he; exact q.injective (hb (hq i) (hq j) he)
  · intro i j he; exact q.injective (hd (hq i) (hq j) he)

/-- Whole-box bound; here different hubs are allowed. Every pair of original
distinct primaries admits at most two original sites. -/
theorem box_bound (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites) {k : ℕ}
    {dx dy : Plane → Addr} (cx : Cap (S.image m.a) dx k) (cy : Cap (S.image m.b) dy k) (u : Box) :
    (S.filter (fun q => box m dx dy q = u)).card ≤ 2*k^2 := by
  classical
  let A := (S.image m.a).filter (fun x => dx x = u.1)
  let B := (S.image m.b).filter (fun y => dy y = u.2)
  let t := S.filter (fun q => box m dx dy q = u)
  have h : t.card ≤ 2*(A ×ˢ B).card := by
    apply card_le_mul_card_image_of_maps_to (f := fun q => (m.a q,m.b q)) ?_ 2 ?_
    · intro q hq
      obtain ⟨hs,he⟩ := mem_filter.mp hq
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hs,congrArg Prod.fst he⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hs,congrArg Prod.snd he⟩⟩
    · intro v _
      let w := t.filter (fun q => (m.a q,m.b q)=v)
      change w.card ≤ 2
      have claim {q} (hq : q ∈ w) : q ∈ m.sites ∧ m.a q = v.1 ∧ m.b q = v.2 := by
        obtain ⟨ht,he⟩ := mem_filter.mp hq
        exact ⟨hS (mem_filter.mp ht).1,congrArg Prod.fst he,congrArg Prod.snd he⟩
      rcases w.eq_empty_or_nonempty with he | ⟨r,hr⟩
      · simp [he]
      obtain ⟨hs,ha,hb⟩ := claim hr
      apply circlePair_le_two v.1 v.2 (ha ▸ hb ▸ m.ab_ne r hs)
      · intro q hq; obtain ⟨hq',ha',_⟩ := claim hq; exact ha' ▸ m.unit_a q hq'
      · intro q hq; obtain ⟨hq',_,hb'⟩ := claim hq; exact hb' ▸ (dist_comm ..).trans (m.unit_b q hq')
  rw [card_product] at h
  exact h.trans (Nat.mul_le_mul_left 2 ((Nat.mul_le_mul (cx u.1) (cy u.2)).trans_eq (sq k).symm))

/-- Local slot numbers in finite endpoint fibers. A slot used at a true endpoint
can be decoded back to precisely that point. No assertion is made on unused slots. -/
structure Slots (P : Finset Plane) (d : Plane → Addr) (k : ℕ) where
  num : Plane → Fin k
  point : Addr → Fin k → Plane
  read : ∀ x ∈ P, point (d x) (num x) = x

/-- Number each finite fiber separately, without padding the finite set of endpoints. -/
def slotsOfCap {P : Finset Plane} {d : Plane → Addr} {k : ℕ} [NeZero k] (cap : Cap P d k) : Slots P d k := by
  classical
  let F (u) := P.filter (fun x => d x = u)
  let enc (u) : F u ↪ Fin k := (F u).equivFin.toEmbedding.trans (Fin.castLEEmb (cap u))
  let num (x) := if h : x ∈ P then enc (d x) ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩ else 0
  let point (u) (j : Fin k) : Plane := if h : ∃ x : F u, enc u x = j then h.choose.val else 0
  refine ⟨num,point,?_⟩
  intro x hx
  let v : F (d x) := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hr : ∃ z : F (d x), enc (d x) z = enc (d x) v := ⟨v,rfl⟩
  change point (d x) (num x) = x
  simp only [num,dif_pos hx]
  change point (d x) (enc (d x) v) = x
  simp only [point,dif_pos hr]
  exact congrArg Subtype.val ((enc (d x)).injective hr.choose_spec)

abbrev Sig (k : ℕ) := (Fin 9 → Fin k) × (Fin 9 → Fin k)

/-- One pair of ordered slot signatures across all retained boxes. -/
def Supports (m : Marks) (S : Finset Plane) (dx dy : Plane → Addr) {k : ℕ}
    (sx sy : Plane → Fin k) (u : Box) (σ : Sig k) : Prop :=
  ∃ (p : Plane) (w : LocalPacket m S dx dy u p), ∀ i, sx (m.a (w.site i)) = σ.1 i ∧ sy (m.b (w.site i)) = σ.2 i

/-- Counting lemma: one signature accommodates many boxes when few marks are in
light visits and each whole box has bounded cardinality. -/
private theorem select_heavy {M V B C : Type*} [DecidableEq V] [DecidableEq B] [DecidableEq C] [Fintype C] [Nonempty C]
    (S : Finset M) (v : M → V) (b : M → B) (R : B → C → Prop) (l h : ℕ)
    (cap : ∀ u, (S.filter (fun q => b q = u)).card ≤ h)
    (heavy : ∀ q ∈ S, l < (S.filter (fun r => v r = v q)).card → ∃ σ, R (b q) σ) :
    ∃ (σ : C) (G : Finset B), (∀ u ∈ G, R u σ) ∧
      S.card ≤ l*(S.image v).card + h*(Fintype.card C * G.card) := by
  classical
  let light (q) := (S.filter (fun r => v r = v q)).card ≤ l
  let cold := S.filter light
  let hot := S.filter (fun q => ¬light q)
  have h₁ : cold.card ≤ l*(S.image v).card := by
    apply card_le_mul_card_image_of_maps_to (f := v) (fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1)
    intro j _
    change (cold.filter (fun r => v r = j)).card ≤ l
    rcases (cold.filter (fun r => v r = j)).eq_empty_or_nonempty with he | ⟨r,hr⟩
    · simp [he]
    obtain ⟨hr',hv⟩ := mem_filter.mp hr
    have hb := (mem_filter.mp hr').2
    dsimp [light] at hb
    rw [hv] at hb
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans hb
  let P := hot.image b
  have h₂ : hot.card ≤ h*P.card := card_le_mul_card_image hot h (fun u _ =>
    (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (cap u))
  have supply (u) (hu : u ∈ P) : ∃ σ, R u σ := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    exact heavy q (mem_filter.mp hq).1 (lt_of_not_ge (mem_filter.mp hq).2)
  let sig (u) := if h : u ∈ P then (supply u h).choose else Classical.arbitrary C
  obtain ⟨σ,_,best⟩ := (univ : Finset C).exists_max_image (fun j => (P.filter (fun u => sig u=j)).card) univ_nonempty
  let G := P.filter (fun u => sig u = σ)
  have h₃ : P.card ≤ (Fintype.card C)*G.card := by
    simpa only [card_univ,Nat.mul_comm G.card] using
      card_le_mul_card_image_of_maps_to (s := P) (t := univ) (f := sig) (fun _ _ => mem_univ _) G.card best
  refine ⟨σ,G,?_,?_⟩
  · intro u hu
    obtain ⟨hp,he⟩ := mem_filter.mp hu
    rw [← he]; simpa only [sig,dif_pos hp] using (supply u hp).choose_spec
  · have hs := card_filter_add_card_filter_not (s := S) light
    change cold.card + hot.card = S.card at hs
    exact hs ▸ Nat.add_le_add h₁ (h₂.trans (Nat.mul_le_mul_left h h₃))

/-- Stronger clean analogue of `Packets.extract`, still naming the actual ordered
sites at one fixed hub in each retained box; it works on any pre-pruned `S`. -/
theorem uniform_boxes (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {k : ℕ} [NeZero k] {dx dy : Plane → Addr} (cx : Cap (S.image m.a) dx k) (cy : Cap (S.image m.b) dy k)
    (sx sy : Plane → Fin k) :
    ∃ (σ : Sig k) (G : Finset Box), (∀ u ∈ G, Supports m S dx dy sx sy u σ) ∧
      S.card ≤ 68*(S.image (visit m dx dy)).card + (2*k^2)*(k^18*G.card) := by
  classical
  have hs : Fintype.card (Sig k) = k^18 := by simp [Sig]; ring
  rw [← hs]
  apply select_heavy S (visit m dx dy) (box m dx dy) (Supports m S dx dy sx sy) 68 (2*k^2) (box_bound m S hS cx cy)
  intro q _ hn
  obtain ⟨w⟩ := packet_in_visit m S hS proper clean dx dy (box m dx dy q) (m.c q) hn
  exact ⟨(fun i => sx (m.a (w.site i)),fun i => sy (m.b (w.site i))),m.c q,w,fun _ => ⟨rfl,rfl⟩⟩

end Erdos104.TruePackets
