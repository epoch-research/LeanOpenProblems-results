import Submission.E713.PackCore

/-! # Counting distinct certifications, and the heavy alternative -/
namespace E713.Pack.Conc
open SimpleGraph Finset Fan Gadget
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (cl : Clusters G)

noncomputable def cert (p : V × V) := cl.marks.filter fun a => p ∈ cl.rel a

@[simp] theorem mem_cert {p : V × V} {a : V} : a ∈ cert cl p ↔ a ∈ cl.marks ∧ p ∈ cl.rel a :=
  mem_filter

theorem cert_common (p : V × V) : cert cl p ⊆ common G p.1 p.2 := by
  intro a ha
  obtain ⟨hm,hp⟩ := (mem_cert cl).mp ha
  obtain ⟨_,hu,hv,_⟩ := cl.good a hm p hp
  exact mem_common.mpr ⟨hu.symm,hv.symm⟩

theorem cert_swap (p : V × V) : cert cl p.swap = cert cl p := by
  ext a; simp only [mem_cert]; exact and_congr_right fun _ => ⟨fun h => cl.symm a p.swap h, cl.symm a p⟩

noncomputable def heavyAt (M : ℕ) (a : V) := (cl.rel a).filter fun p => M ≤ (cert cl p).card

/-- Separate light *certifications* from heavy ones before averaging over marks. -/
theorem split_mass {R K C M : ℕ} (win : Window G R K) (hmass : R^4 ≤ C * cl.total G) :
    R^4 ≤ 2*C*M*(cl.allPairs G).card ∨
    ∃ a ∈ cl.marks, R^2 ≤ 2*C*(heavyAt cl M a).card := by
  classical
  let P := cl.allPairs G
  let light := P.filter fun p => ¬ M ≤ (cert cl p).card
  let thin (a : V) := (cl.rel a).filter fun p => ¬ M ≤ (cert cl p).card
  have flip : (∑ a ∈ cl.marks, (thin a).card) = ∑ p ∈ light, (cert cl p).card := by
    have eqn (a : V) (ha : a ∈ cl.marks) : thin a = light.filter (· ∈ cl.rel a) := by
      ext p; simp only [light,thin,mem_filter]; exact ⟨fun ⟨h,h'⟩ => ⟨⟨mem_biUnion.mpr ⟨a,ha,h⟩,h'⟩,h⟩,fun h => ⟨h.2,h.1.2⟩⟩
    calc
      _ = ∑ a ∈ cl.marks, (light.filter (· ∈ cl.rel a)).card := sum_congr rfl fun a ha => congrArg card (eqn a ha)
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun a p => p ∈ cl.rel a)
  have small : (∑ a ∈ cl.marks, (thin a).card) ≤ P.card*M := by
    rw [flip]; calc
      _ ≤ ∑ _ ∈ light, M := sum_le_sum fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right M (card_filter_le (s := P) _)
  have eqn : cl.total G = (∑ a ∈ cl.marks, (heavyAt cl M a).card) + ∑ a ∈ cl.marks, (thin a).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun a _ => (card_filter_add_card_filter_not ..).symm
  by_contra! h
  have bound : (2*C)*(∑ a ∈ cl.marks, (heavyAt cl M a).card) ≤ R^2*R^2 := by
    rw [mul_sum]; calc
      _ ≤ ∑ _ ∈ cl.marks, R^2 := sum_le_sum fun a ha => (h.2 a ha).le
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (R^2) (card_le_univ cl.marks |>.trans win.card_le)
  rw [eqn] at hmass
  have hl : 2*C*M*P.card < R^4 := h.1
  nlinarith only [hmass,bound,hl,Nat.mul_le_mul_left (2*C) small]

/-- At a fixed label, at most one marked room contributes anything. -/
private theorem room_neigh {K R : ℕ} (win : Window G R K) (z : V) :
    ∃ U : Finset V, U.card ≤ K*R ∧ ∀ a ∈ cl.marks, z ∈ cl.rooms a → N G a ⊆ U := by
  by_cases h : ∃ a ∈ cl.marks, z ∈ cl.rooms a
  · obtain ⟨a,ha,hz⟩ := h
    refine ⟨N G a,win.max_deg a,?_⟩
    intro b hb hz'; by_cases e : a = b
    · subst b; rfl
    exact (disjoint_left.mp (cl.separated a ha b hb e) hz hz').elim
  · exact ⟨∅,by simp,fun a ha hz => (h ⟨a,ha,hz⟩).elim⟩

private theorem one_pin (p : V × V) (hp : p ∈ cl.allPairs G) :
    ∃ P : PinAt G p.1 p.2, ∀ z ∈ univ.map P.whole,
      z = p.1 ∨ z = p.2 ∨ (G.Adj z p.1 ∧ G.Adj z p.2) ∨
        ∃ a ∈ cl.marks, z ∈ cl.rooms a ∧ G.Adj a p.1 ∧ G.Adj a p.2 := by
  obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
  obtain ⟨_,hx,hy,hc⟩ := cl.good a ha p hp
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card (s := {a}) (t := common G p.1 p.2) (by rw [card_singleton]; exact hc)
  obtain ⟨P,hP⟩ := cl.buildPin a ha p hp b hb (by simpa using hba)
  refine ⟨P,?_⟩; intro z hz; obtain ⟨(e|q),_,rfl⟩ := mem_map.mp hz
  · cases e
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  rcases mem_insert.mp (hP q) with he | hr
  · right; right; left; change G.Adj (P.inside q) _ ∧ G.Adj (P.inside q) _; rw [he]
    exact ⟨(mem_common.mp hb).1.symm,(mem_common.mp hb).2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,hr,hx,hy⟩))

/-- Use one pin per distinct pair. Both conditional bounds hold for the same choice. -/
theorem loaded_of_many {R K B L : ℕ} (win : Window G R K) (hR : 1 ≤ R)
    (many : R^4 ≤ B*(cl.allPairs G).card) (hB : B ≤ L)
    (hL : 2+4*K^2 ≤ L) (hL' : 1+2*K ≤ L) : ∃ E : Bottom G, E.Loaded G R L := by
  choose pins hpins using one_pin cl
  let E : Bottom G := ⟨cl.allPairs G,pins⟩
  have cover (z : V) : ∃ U : Finset V, U.card ≤ 2*K*R ∧
      ∀ p ∈ E.rel, z ∈ E.parts G p → z = p.1 ∨ z = p.2 ∨ p ∈ U ×ˢ U := by
    obtain ⟨W,hW,hw⟩ := room_neigh cl win z
    refine ⟨N G z ∪ W, (card_union_le ..).trans (by have := win.max_deg z; change (N G z).card ≤ K*R at this; nlinarith only [this,hW]),?_⟩
    intro p hp hz
    have h := hpins p hp z (by simpa only [Bottom.parts, dif_pos hp,E] using hz)
    rcases h with he|he|⟨ha,hb⟩|⟨a,ha,hz,h1,h2⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (mem_product.mpr ⟨mem_union_left _ ((G.mem_neighborFinset ..).mpr ha),mem_union_left _ ((G.mem_neighborFinset ..).mpr hb)⟩))
    · exact Or.inr (Or.inr (mem_product.mpr ⟨mem_union_right _ (hw a ha hz ((G.mem_neighborFinset ..).mpr h1)),mem_union_right _ (hw a ha hz ((G.mem_neighborFinset ..).mpr h2))⟩))
  refine ⟨E,many.trans (Nat.mul_le_mul_right _ hB),?_,?_,?_⟩
  · intro z; obtain ⟨U,hU,hu⟩ := cover z
    have sub : (E.rel.filter fun p => z ∈ E.parts G p) ⊆
        ({z} ×ˢ univ ∪ univ ×ˢ {z}) ∪ U ×ˢ U := by
      intro p hp; obtain ⟨hp,hz⟩ := mem_filter.mp hp
      rcases hu p hp hz with he|he|h
      · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr he.symm,mem_univ _⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr he.symm⟩))
      · exact mem_union_right _ h
    refine (card_le_card sub).trans ((card_union_le ..).trans ((Nat.add_le_add_right (card_union_le ..) _).trans ?_))
    simp only [card_product,card_singleton,one_mul,mul_one,card_univ]
    nlinarith only [win.card_le,Nat.mul_le_mul hU hU,Nat.mul_le_mul_right (R^2) hL]
  · intro d z hzd; obtain ⟨U,hU,hu⟩ := cover z
    have sub : (E.rel.filter fun p => p.1 = d ∧ z ∈ E.parts G p) ⊆ {d} ×ˢ insert z U := by
      intro p hp; obtain ⟨hp,hd,hz⟩ := mem_filter.mp hp
      refine mem_product.mpr ⟨mem_singleton.mpr hd,?_⟩
      rcases hu p hp hz with he|he|h
      · exact (hzd (he.trans hd)).elim
      · exact mem_insert.mpr (Or.inl he.symm)
      · exact mem_insert_of_mem (mem_product.mp h).2
    refine (card_le_card sub).trans ?_; simp only [card_product,card_singleton,one_mul]
    have := card_insert_le z U; nlinarith only [this,hU,hR,Nat.mul_le_mul_right R hL']
  · intro d z hzd; obtain ⟨U,hU,hu⟩ := cover z
    have sub : (E.rel.filter fun p => p.2 = d ∧ z ∈ E.parts G p) ⊆ insert z U ×ˢ {d} := by
      intro p hp; obtain ⟨hp,hd,hz⟩ := mem_filter.mp hp
      refine mem_product.mpr ⟨?_,mem_singleton.mpr hd⟩
      rcases hu p hp hz with he|he|h
      · exact mem_insert.mpr (Or.inl he.symm)
      · exact (hzd (he.trans hd)).elim
      · exact mem_insert_of_mem (mem_product.mp h).1
    refine (card_le_card sub).trans ?_; simp only [card_product,card_singleton,mul_one]
    have := card_insert_le z U; nlinarith only [this,hU,hR,Nat.mul_le_mul_right R hL']

/-- Enough certifying centers make a pin robust to a prescribed forbidden set. -/
theorem robust {p : V × V} (Z : Finset V) (h : Z.card+1 < (cert cl p).card) :
    ∃ P : PinAt G p.1 p.2, Disjoint (univ.map P.inside) Z := by
  have ex : ∃ a ∈ cert cl p, Disjoint (cl.rooms a) Z := by
    by_contra! hn
    have small := card_le_card_of_forall_subsingleton (s := cert cl p) (t := Z) (r := fun a z => z ∈ cl.rooms a)
      (fun a ha => by obtain ⟨z,hz,hZ⟩ := not_disjoint_iff.mp (hn a ha); exact ⟨z,hZ,hz⟩)
      (fun z _ a ha b hb => by
        change a ∈ cert cl p ∧ z ∈ cl.rooms a at ha
        change b ∈ cert cl p ∧ z ∈ cl.rooms b at hb
        obtain ⟨ha,hz⟩ := ha; obtain ⟨hb,hz'⟩ := hb
        by_contra ne; exact disjoint_left.mp (cl.separated _ ((mem_cert cl).mp ha).1 _ ((mem_cert cl).mp hb).1 ne) hz hz')
    omega
  obtain ⟨a,ha,hroom⟩ := ex
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card ((card_insert_le a Z).trans_lt h)
  obtain ⟨hba,hbZ⟩ := not_or.mp (fun hh => hb' (mem_insert.mpr hh))
  obtain ⟨P,hP⟩ := cl.buildPin a ((mem_cert cl).mp ha).1 p ((mem_cert cl).mp ha).2 b (cert_common cl p hb) hba
  refine ⟨P,disjoint_left.mpr ?_⟩; intro z hz hzZ; obtain ⟨q,_,rfl⟩ := mem_map.mp hz
  exact (mem_insert.mp (hP q)).elim (fun he => hbZ (he ▸ hzZ)) (fun hr => disjoint_left.mp hroom hr hzZ)

end E713.Pack.Conc
