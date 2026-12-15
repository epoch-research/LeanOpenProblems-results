import Submission.Paired

/-!
# The local prediction bound for a single probe

Choose the minimum degree over both colors. Any singleton certificate for a
neighbor in the minimizing color using a probe in that same neighborhood must
use a twin of the minimizing vertex. Removing the twins thus bounds the degree.
-/

namespace Erdos61

open SimpleGraph Finset Function Obstruction

variable {V : Type} (G : SimpleGraph V)

noncomputable def side (s : Finset V) (b : Bool) (x : V) : Finset V := by
  classical
  exact {z ∈ s | z ≠ x ∧ (G.Adj z x ↔ b = true)}

lemma mem_side {s : Finset V} {x z : V} {b : Bool} :
    z ∈ side G s b x ↔ z ∈ s ∧ z ≠ x ∧ (G.Adj z x ↔ b = true) := by
  classical
  simp [side]

variable [Finite V]

private lemma min_side {d : ℕ} (hl : LocalRead G 1 d) (s : Finset V) (h : s.Nonempty) :
    ∃ y ∈ s, ∃ b, #(side G s b y) ≤ size G ^ d + homSize G := by
  classical
  let W := s ×ˢ (univ : Finset Bool)
  obtain ⟨⟨y,b⟩,hy,hm⟩ := W.exists_min_image (fun p => #(side G s p.2 p.1))
    (h.product (by simp))
  have hys := (mem_product.mp hy).1
  let A := side G s b y
  have hmin (z : V) (hz : z ∈ s) (a : Bool) : #A ≤ #(side G s a z) :=
    hm (z,a) (mem_product.mpr ⟨hz,mem_univ _⟩)
  have hyA : y ∉ A := by simp [A,mem_side]
  let C := {z ∈ A | insert z (side G s b z) = insert y A}
  have hCA : C ⊆ A := filter_subset _ _
  have hC {z w : V} (hz : z ∈ C) (hw : w ∈ C) (hne : z ≠ w) :
      G.Adj z w ↔ b = true := by
    have hz' : z ∈ insert w (side G s b w) := by
      rw [(mem_filter.mp hw).2]
      exact mem_insert_of_mem (hCA hz)
    exact ((mem_side G).mp ((mem_insert.mp hz').resolve_left hne)).2.2
  have hc : #C ≤ homSize G := by
    by_cases hb : b = true
    · have hh : G.IsClique (↑C : Set V) := fun _ hz _ hw he => (hC hz hw he).mpr hb
      exact le_max_of_le_right hh.card_le_cliqueNum
    · have hh : G.IsIndepSet (↑C : Set V) := fun _ hz _ hw he h' => hb ((hC hz hw he).mp h')
      exact le_max_of_le_left hh.card_le_indepNum
  let T := A \ C
  have ht : #T ≤ size G ^ d := by
    by_contra! hn
    let f := Embedding.subtype (· ∈ T)
    have hT (x : T) : x.val ∈ A := (mem_sdiff.mp x.property).1
    have hcard : size (G.comap f) ^ d < Fintype.card T := by
      rw [Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (size_pull _ _) _) hn
    obtain ⟨x,S,hS,hcS,hx,_,hs⟩ := hl f y (fun x => ((mem_side G).mp (hT x)).2.1) hcard
    have hx' : G.Adj (f x) y ↔ b = true := ((mem_side G).mp (hT x)).2.2
    obtain ⟨z,hz,hsub⟩ : ∃ z ∈ T, S ⊆ {z} := by
      by_cases he : S.Nonempty
      · obtain ⟨u,hu⟩ := he
        obtain ⟨i,_,rfl⟩ := mem_map.mp (hS hu)
        exact ⟨f i,i.property,fun v hv => mem_singleton.mpr (card_le_one.mp hcS v hv _ hu)⟩
      · exact ⟨f x,x.property,by simp [not_nonempty_iff_eq_empty.mp he]⟩
    obtain ⟨hzA,hzC⟩ := mem_sdiff.mp hz
    obtain ⟨hzs,hzy,hzb⟩ := (mem_side G).mp hzA
    have hch (v : V) (hv : v ∈ s) (hne : v ≠ y) (hvz : v ≠ z)
        (hp : G.Adj v z ↔ G.Adj (f x) z) : v ∈ A := by
      refine (mem_side G).mpr ⟨hv,hne,(hs v hne ?_ ?_).trans hx'⟩
      · exact fun h' => hvz (mem_singleton.mp (hsub h'))
      · intro w hw
        rw [mem_singleton.mp (hsub hw)]
        exact hp
    by_cases hcol : G.Adj (f x) z ↔ b = true
    · have hinc : insert z (side G s b z) ⊆ insert y A := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · exact mem_insert_of_mem hzA
        by_cases hvy : v = y
        · exact mem_insert.mpr (.inl hvy)
        obtain ⟨hvs,hvz,hvb⟩ := (mem_side G).mp hv
        exact mem_insert_of_mem (hch v hvs hvy hvz (hvb.trans hcol.symm))
      apply hzC
      refine mem_filter.mpr ⟨hzA,eq_of_subset_of_card_le hinc ?_⟩
      rw [card_insert_of_notMem hyA,card_insert_of_notMem (by simp [mem_side])]
      exact Nat.succ_le_succ (hmin z hzs b)
    · have hinc : insert z (side G s (!b) z) ⊆ A := by
        intro v hv
        rcases mem_insert.mp hv with rfl|hv
        · exact hzA
        obtain ⟨hvs,hvz,hvb⟩ := (mem_side G).mp hv
        have hnot : ((!b) = true) ↔ ¬ (b = true) := by cases b <;> decide
        rw [hnot] at hvb
        apply hch v hvs _ hvz (by tauto)
        intro he
        rw [he,G.adj_comm] at hvb
        tauto
      have hc' := card_le_card hinc
      rw [card_insert_of_notMem (by simp [mem_side])] at hc'
      exact Nat.not_succ_le_self _ (le_trans hc' (hmin z hzs (!b)))
  refine ⟨y,hys,b,?_⟩
  have hsum := Nat.add_le_add ht hc
  unfold T at hsum
  rw [card_sdiff_add_card_eq_card hCA] at hsum
  exact hsum

omit [Finite V] in
private lemma collect {limit : ℕ}
    (hl : ∀ s : Finset V, s.Nonempty → ∃ y ∈ s, ∃ b, #(side G s b y) ≤ limit) (s : Finset V) :
    ∃ a ⊆ s, ∃ b ⊆ s, G.IsClique (↑a : Set V) ∧ G.IsIndepSet (↑b : Set V) ∧
      #s ≤ (#a + #b) * (limit + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨y,hy,c,hc⟩ := hl s he
      let D := insert y (side G s c y)
      let T := s \ D
      have hyT : y ∉ T := by simp [T,D]
      have hTs : T ⊆ s := sdiff_subset
      obtain ⟨a,ha,b,hb,ha',hb',hk⟩ := ih T ⟨hTs,fun hh => hyT (hh hy)⟩
      have h (x : V) (hx : x ∈ T) : x ≠ y ∧ ¬(G.Adj y x ↔ c = true) := by
        have hxy : x ≠ y := fun eq => hyT (eq ▸ hx)
        refine ⟨hxy,fun hh => (mem_sdiff.mp hx).2 (mem_insert_of_mem ?_)⟩
        exact (mem_side G).mpr ⟨hTs hx,hxy,(G.adj_comm _ _).trans hh⟩
      have hle : #s ≤ (#a + #b + 1) * (limit + 1) := by
        rw [Nat.add_mul,one_mul]
        have hd : #D ≤ limit + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ hc)
        have hs : #s ≤ #T + #D := by
          apply le_trans _ (card_union_le T D)
          exact card_le_card (by intro x hx; by_cases h' : x ∈ D <;> simp [T,h',hx])
        exact hs.trans (Nat.add_le_add hk hd)
      cases c with
      | false =>
        refine ⟨insert y a,insert_subset hy (ha.trans hTs),b,hb.trans hTs,?_,hb',?_⟩
        · rw [coe_insert,isClique_insert]
          exact ⟨ha',fun x hx _ => by simpa using (h x (ha hx)).2⟩
        · rw [card_insert_of_notMem (fun hh => hyT (ha hh))]
          convert hle using 2; omega
      | true =>
        refine ⟨a,ha.trans hTs,insert y b,insert_subset hy (hb.trans hTs),ha',?_,?_⟩
        · rw [coe_insert,← isClique_compl,isClique_insert]
          exact ⟨by simpa using hb',fun x hx hxy => ⟨hxy,by simpa using (h x (hb hx)).2⟩⟩
        · rw [card_insert_of_notMem (fun hh => hyT (hb hh)),← add_assoc]
          exact hle
    · exact ⟨∅,empty_subset _,∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp he]⟩

omit [Finite V] in
/-- Polynomial order bound for one-probe local prediction. -/
theorem localRead_one [Fintype V] {d : ℕ} (hl : LocalRead G 1 d) :
    Fintype.card V ≤ (homSize G + homSize G) * (size G ^ d + homSize G + 1) := by
  obtain ⟨a,_,b,_,ha,hb,h⟩ := collect G (min_side G hl) univ
  rw [card_univ] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add
    (le_max_of_le_right ha.card_le_cliqueNum) (le_max_of_le_left hb.card_le_indepNum)))

omit [Finite V] in
/-- The exponent version, including the vacuous zero-probe case. -/
theorem localRead_small [Fintype V] {m d : ℕ} (hm : m ≤ 1) (h : LocalRead G m d) :
    Fintype.card V ≤ size G ^ (d+4) := by
  have h' : LocalRead G 1 d := by
    intro X _ f y hy hh
    obtain ⟨x,S,hs,hc,hx⟩ := h f y hy hh
    exact ⟨x,S,hs,hc.trans hm,hx⟩
  have hk : 2 ≤ size G := size_ge _
  have h1 : homSize G + homSize G ≤ size G ^ 2 := by unfold size; nlinarith
  have h2 : size G ^ d + homSize G + 1 ≤ size G ^ (d+2) := by
    have hp : 0 < size G := by omega
    have ha : size G ^ d ≤ size G ^ (d+1) := Nat.pow_le_pow_right hp (by omega)
    have hb : homSize G + 1 ≤ size G ^ (d+1) := by
      refine le_trans (b := size G ^ 1) ?_ (Nat.pow_le_pow_right hp (by omega))
      rw [pow_one]; unfold size; omega
    rw [show d+2 = (d+1)+1 by omega,pow_succ]
    exact le_trans (b := size G ^ (d+1) * 2) (by omega) (Nat.mul_le_mul_left _ hk)
  refine (localRead_one G h').trans ((Nat.mul_le_mul h1 h2).trans ?_)
  rw [← pow_add,show 2 + (d+2) = d+4 by omega]

/-- It suffices to handle local prediction involving at least two probes. -/
theorem finiteBound_iff_multiProbe :
    (∀ {X : Type} [Fintype X] (A : SimpleGraph X), FiniteBound A) ↔
    (∀ m d : ℕ, 2 ≤ m → ∃ b : ℕ, ∀ {V : Type} [Fintype V] (B : SimpleGraph V),
      LocalRead B m d → Fintype.card V ≤ size B ^ b) := by
  rw [finiteBound_iff_localRead]
  constructor
  · exact fun h m d _ => h m d
  intro h m d
  by_cases hm : 2 ≤ m
  · exact h m d hm
  · exact ⟨d+4,fun B hb => localRead_small B (by omega) hb⟩

omit [Finite V] in
/-- A failure can be witnessed on a core with arbitrarily large minimum degrees
in both colors, still subject to the same local prediction bound. -/
theorem core_of_failure {X : Type} [Fintype X] {A : SimpleGraph X} (ha : ¬FiniteBound A) :
    ∃ m d : ℕ, ∀ b : ℕ, ∃ (W : Type) (_ : Fintype W) (B : SimpleGraph W),
      ¬Contains B A ∧ SignalBound B m d ∧ Nonempty W ∧
      ∀ y : W, ∀ c, size B ^ b < #(side B univ c y) := by
  classical
  obtain ⟨m,d,hd⟩ := signals_of_failure ha
  refine ⟨m,d,?_⟩
  intro b
  obtain ⟨U,hU,F,hF,hbig,hs⟩ := hd (2+(b+1))
  have hk := size_ge F
  have hcore : ∃ s : Finset U, s.Nonempty ∧ ∀ y ∈ s, ∀ c, size F ^ b < #(side F s c y) := by
    by_contra! hn
    obtain ⟨a,_,t,_,hc,hi,h⟩ := collect F hn univ
    rw [card_univ] at h
    apply (not_le_of_gt hbig)
    have h1 : #a + #t ≤ size F ^ 2 := by
      have h2 : #a ≤ homSize F := le_max_of_le_right hc.card_le_cliqueNum
      have h3 : #t ≤ homSize F := le_max_of_le_left hi.card_le_indepNum
      unfold size; nlinarith
    have h4 : size F ^ b + 1 ≤ size F ^ (b+1) := by
      rw [pow_succ]
      have hp : 0 < size F ^ b := pow_pos (by omega) _
      nlinarith
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul h1 h4)
  obtain ⟨s,hne,hmin⟩ := hcore
  let f := Embedding.subtype (· ∈ s)
  refine ⟨s,inferInstance,F.comap f,?_,hs f,Finset.nonempty_coe_sort.mpr hne,?_⟩
  · rintro ⟨g,hg⟩; exact hF ⟨g.trans f,hg⟩
  intro y c
  have he : (side (F.comap f) univ c y).map f = side F s c y.val := by
    ext x
    rw [mem_map,mem_side]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,f.injective.ne ((mem_side _).mp hw).2.1,((mem_side _).mp hw).2.2⟩
    · rintro ⟨hx,hxy,hg⟩
      exact ⟨⟨x,hx⟩,(mem_side _).mpr ⟨mem_univ _,fun h => hxy (congrArg Subtype.val h),hg⟩,rfl⟩
  rw [← card_map (f := f),he]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (size_pull _ _) _) (hmin _ y.property c)

end Erdos61
