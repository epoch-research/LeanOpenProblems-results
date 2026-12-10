import Submission.ShadowHostBudget

/-! A terminal barrier abstracts just what the ordinary partial `Q` copy
certifies. The first-label count is uniform over *all* such barriers, not
a count of paths at a single chosen copy. -/
namespace Shadow713.Host
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem pull_cap {A B : Type*} (S : Finset A) (T : Finset B) (f : A → B) (hf : Set.InjOn f S) :
    (S.filter fun x ↦ f x ∈ T).card ≤ T.card :=
  card_le_card_of_injOn f (fun _ h ↦ (mem_filter.mp h).2) (hf.mono (by exact_mod_cast filter_subset ..))

theorem veto_cap {A B I : Type*} [Fintype I] (S : Finset A) (T : Finset B) (f : I → A → B)
    (hf : ∀ i, Set.InjOn (f i) S) : (S.filter fun x ↦ ∃ i, f i x ∈ T).card ≤ Fintype.card I*T.card := by
  refine (Marked.by_cover _ univ (fun i ↦ S.filter fun x ↦ f i x ∈ T) T.card ?_ (fun i _ ↦ pull_cap S T _ (hf i))).trans_eq (by simp)
  intro x hx; obtain ⟨h,i,hi⟩ := mem_filter.mp hx; exact ⟨i,mem_univ _,mem_filter.mpr ⟨h,hi⟩⟩

structure Barrier (G : SimpleGraph V) (l w : V) (S : Finset V) : Prop where
  size : S.card ≤ 45
  hit : ∀ h z m, Path4 G l h z m w → h ∈ S ∨ z ∈ S ∨ m ∈ S

def Presented (G : SimpleGraph V) (l w h z m : V) : Prop := Path4 G l h z m w ∧
  ∃ S, Barrier G l w S ∧ h ∈ S ∧ z ∉ S ∧ m ∉ S

def atZ (G : SimpleGraph V) (l w z : V) := univ.filter fun h ↦ ∃ m, Presented G l w h z m

def atM (G : SimpleGraph V) (l w m : V) := univ.filter fun h ↦ ∃ z, Presented G l w h z m

def firsts (G : SimpleGraph V) (l w : V) := univ.filter fun h ↦ ∃ z m, Presented G l w h z m

def marks (G : SimpleGraph V) := univ.filter fun q : V × V ↦ ∃ l, q.1 ∈ firsts G l q.2

theorem atZ_card (l w z : V) : (atZ G l w z).card ≤ 46 := by
  rcases (atZ G l w z).eq_empty_or_nonempty with he|⟨h₀,h₀'⟩; · simp [he]
  obtain ⟨m,P,S,bar,_,hz,hm⟩ := (mem_filter.mp h₀').2
  have hsub : atZ G l w z ⊆ insert m S := by
    intro h hh; obtain ⟨m',P',_⟩ := (mem_filter.mp hh).2
    by_cases d : h = m; · simp [d]
    obtain ⟨_,_,e,f,lw,lz,lm,_,_,zw⟩ := P; obtain ⟨a,b,_,_,_,_,_,_,hw,_⟩ := P'
    rcases bar.hit h z m ⟨a,b,e,f,lw,lz,lm,d,hw,zw⟩ with hh|hh|hh
    · exact mem_insert_of_mem hh
    · exact (hz hh).elim
    · exact (hm hh).elim
  have := (card_le_card hsub).trans (card_insert_le ..); have := bar.size; omega

theorem atM_card (l w m : V) : (atM G l w m).card ≤ 2115 := by
  rcases (atM G l w m).eq_empty_or_nonempty with he|⟨h₀,h₀'⟩; · simp [he]
  obtain ⟨z,_,S,bar,_,_,hm⟩ := (mem_filter.mp h₀').2
  have hsub : atM G l w m ⊆ S ∪ S.biUnion (atZ G l w) := by
    intro h hh; obtain ⟨z',P⟩ := (mem_filter.mp hh).2
    rcases bar.hit _ _ _ P.1 with hh|hh|hh
    · exact mem_union_left _ hh
    · exact mem_union_right _ (mem_biUnion.mpr ⟨z',hh,mem_filter.mpr ⟨mem_univ _,m,P⟩⟩)
    · exact (hm hh).elim
  have h := (card_le_card hsub).trans (card_union_le ..)
  have := card_biUnion_le_card_mul S (atZ G l w) 46 (fun _ _ ↦ atZ_card ..); have := bar.size; omega

theorem firsts_card (l w : V) : (firsts G l w).card ≤ 100000 := by
  rcases (firsts G l w).eq_empty_or_nonempty with he|⟨h₀,h₀'⟩; · simp [he]
  obtain ⟨z,m,_,S,bar,_,_,_⟩ := (mem_filter.mp h₀').2
  have sub : firsts G l w ⊆ S ∪ S.biUnion (atZ G l w) ∪ S.biUnion (atM G l w) := by
    intro h hh; obtain ⟨z',m',P⟩ := (mem_filter.mp hh).2
    rcases bar.hit _ _ _ P.1 with hh|hh|hh
    · exact mem_union_left _ (mem_union_left _ hh)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_,hh,mem_filter.mpr ⟨mem_univ _,m',P⟩⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,hh,mem_filter.mpr ⟨mem_univ _,z',P⟩⟩)
  have := (card_le_card sub).trans (card_union_le ..); have := card_union_le S (S.biUnion (atZ G l w))
  have := card_biUnion_le_card_mul S _ 46 (fun z _ ↦ atZ_card (G := G) l w z)
  have := card_biUnion_le_card_mul S _ 2115 (fun m _ ↦ atM_card (G := G) l w m); have := bar.size; omega

theorem Barrier.poor (sqf : SquareFree G) {S : Finset V} {l w : V} (H : Barrier G l w S) :
    (centres G l w).card ≤ 135 := by
  let f : Fin 3 → V → V := ![spoke G l,id,spoke G w]
  have hf : ∀ i, Set.InjOn (f i) (centres G l w) := by intro i; fin_cases i; exacts [first_inj sqf ..,injective_id.injOn,last_inj sqf ..]
  have sub : centres G l w ⊆ (centres G l w).filter fun x ↦ ∃ i, f i x ∈ S := by
    intro x hx; refine mem_filter.mpr ⟨hx,?_⟩; rcases H.hit _ _ _ (from_centre hx).1 with h|h|h
    exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩]
  have hh : (centres G l w).card ≤ Fintype.card (Fin 3)*S.card := by
    refine (Marked.by_cover _ univ (fun i ↦ (centres G l w).filter fun x ↦ f i x ∈ S) S.card ?_ (fun i _ ↦ pull_cap _ _ _ (hf i))).trans_eq (by simp)
    intro x hx; obtain ⟨i,hi⟩ := (mem_filter.mp (sub hx)).2; exact ⟨i,mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩
  simp only [Fintype.card_fin] at hh; have := H.size; omega

def poor (G : SimpleGraph V) := univ.filter fun q : V × V ↦ (centres G q.1 q.2).card ≤ 135

theorem marks_card (sqf : SquareFree G) : (marks G).card ≤ (poor G).card*100000 := by
  refine Marked.by_cover _ _ (fun q : V × V ↦ (firsts G q.1 q.2).image (fun h ↦ (h,q.2))) 100000 ?_ (fun q _ ↦ card_image_le.trans (firsts_card ..))
  rintro ⟨h,w⟩ hh; obtain ⟨l,hl⟩ := (mem_filter.mp hh).2; obtain ⟨z,m,_,S,bar,_,_,_⟩ := (mem_filter.mp hl).2
  exact ⟨(l,w),mem_filter.mpr ⟨mem_univ _,bar.poor sqf⟩,mem_image_of_mem _ hl⟩

variable {k e t : ℝ} {d : ℕ}

theorem poor_bound (sqf : SquareFree G) (B : Budget G k e d) (hk : 270 ≤ k) :
    ((poor G).card : ℝ) ≤ 4*e*k^6 := by
  have kp : 0 < k := by linarith
  have ep := B.small
  apply le_of_mul_le_mul_right (a := k/2) _ (by positivity)
  calc _ = ∑ _q ∈ poor G, k/2 := by simp
       _ ≤ ∑ q ∈ poor G, deficit G ((1+e)*k) q := by
         apply sum_le_sum; intro q hq; have hh := (mem_filter.mp hq).2
         have hc : (blockV G q.1 q.2).card ≤ 135 := by
           by_cases f : Far G q.1 q.2; · rwa [far_eq f]
           simp [blockV,f]
         dsimp [deficit]; linarith only [show ((blockV G q.1 q.2).card:ℝ) ≤ 135 by exact_mod_cast hc,hk,mul_nonneg ep.le kp.le]
       _ ≤ _ := (sum_le_univ_sum_of_nonneg (fun q ↦ B.def_nonneg sqf q)).trans (B.def_sum.trans_eq (by ring))

/-- Unusable first neighbors: either there is no far safe channel starting
there, or using it would present an old/exterior-tail blocker. -/
def starts (G : SimpleGraph V) (a b : V) := (blockV G a b).image (spoke G a)
def markedNb (G : SimpleGraph V) (a b : V) := (Support.nb G a).filter fun h ↦ (h,b) ∈ marks G
def waste (G : SimpleGraph V) (a b : V) := (Support.nb G a \ starts G a b) ∪ markedNb G a b
def irregular (G : SimpleGraph V) (k t : ℝ) := univ.filter fun q : V × V ↦ ¬ Far G q.1 q.2 ∨ t*k < (waste G q.1 q.2).card

theorem markedNb_sum (B : Budget G k e d) : ∑ q : V × V, (markedNb G q.1 q.2).card ≤ (marks G).card*d := by
  let rel (q m : V × V) := m.2 = q.2 ∧ G.Adj q.1 m.1
  calc _ ≤ ∑ q, ((marks G).filter (rel q)).card := by
         apply sum_le_sum; intro q _; apply card_le_card_of_injOn (fun h ↦ (h,q.2))
         · intro h hh; obtain ⟨hn,hm⟩ := mem_filter.mp hh; exact mem_filter.mpr ⟨hm,rfl,Support.mem_nb.mp hn⟩
         · intro a _ b _ he; exact congrArg Prod.fst he
       _ = ∑ m ∈ marks G, (univ.filter fun q ↦ rel q m).card := by
         convert transpose univ (marks G) rel using 2 with a <;> congr 1 <;> ext <;> simp
       _ ≤ ∑ _m ∈ marks G, d := by
         apply sum_le_sum; intro m _; apply le_trans _ (B.cap m.1)
         apply card_le_card_of_injOn (t := Support.nb G m.1) Prod.fst
         · intro q hq; exact Support.mem_nb.mpr (mem_filter.mp hq).2.2.symm
         · intro a ha b hb h; exact Prod.ext h ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)
       _ = _ := by simp

theorem regular_budget (sqf : SquareFree G) (B : Budget G k e d) (hk : 270 ≤ k) (ht : t ≤ 1) :
    ((irregular G k t).card : ℝ)*(t*k) ≤ 800002*e*k^7 := by
  let L := (1+e)*k
  have kp : 0 < k := by linarith
  have ep := B.small
  have hc (q : V × V) (hq : q ∈ irregular G k t) : t*k ≤ deficit G L q + (markedNb G q.1 q.2).card := by
    by_cases f : Far G q.1 q.2
    · have hw := ((mem_filter.mp hq).2).resolve_left (not_not.mpr f)
      have hsub : starts G q.1 q.2 ⊆ Support.nb G q.1 := by
        intro h hh; obtain ⟨z,hz,rfl⟩ := mem_image.mp hh; exact Support.mem_nb.mpr (spoke_edges (mem_blockV.mp hz).2.1).1
      have hcard : (starts G q.1 q.2).card = (blockV G q.1 q.2).card := by
        unfold starts; rw [far_eq f,card_image_of_injOn (first_inj sqf ..)]
      have hdiff := card_sdiff_add_card_eq_card hsub
      rw [hcard,Support.card_nb] at hdiff
      have hw' := card_union_le (Support.nb G q.1 \ starts G q.1 q.2) (markedNb G q.1 q.2)
      change (waste G q.1 q.2).card ≤ _ at hw'
      dsimp only [deficit]; have hd' : (deg G q.1 : ℝ) ≤ L := (Nat.cast_le.mpr (B.cap _)).trans B.sharp
      have h₁ := congrArg (Nat.cast (R := ℝ)) hdiff; push_cast at h₁
      have h₂ := (Nat.cast_le (α := ℝ)).mpr hw'; push_cast at h₂
      linarith only [hw,h₁,h₂,hd']
    · simp only [deficit,blockV,if_neg f,card_empty,Nat.cast_zero,sub_zero,L]
      linarith only [mul_le_mul_of_nonneg_right ht kp.le,mul_nonneg ep.le kp.le,Nat.cast_nonneg (α := ℝ) (markedNb G q.1 q.2).card]
  have hmark := (Nat.cast_le (α := ℝ)).mpr (marks_card sqf); push_cast at hmark
  have hms := (Nat.cast_le (α := ℝ)).mpr (markedNb_sum B); push_cast at hms
  have hmcap : ((marks G).card:ℝ) ≤ (4*e*k^6)*100000 := hmark.trans (mul_le_mul_of_nonneg_right (poor_bound sqf B hk) (by norm_num))
  have hmm := mul_le_mul hmcap B.two (Nat.cast_nonneg _) (by positivity)
  calc _ = ∑ _q ∈ irregular G k t, t*k := by simp
       _ ≤ _ := sum_le_sum hc
       _ ≤ ∑ q, (deficit G L q + (markedNb G q.1 q.2).card) := sum_le_univ_sum_of_nonneg (fun q ↦ add_nonneg (B.def_nonneg sqf _) (Nat.cast_nonneg _))
       _ ≤ _ := by rw [sum_add_distrib]; linarith only [B.def_sum,hms,hmm]

end
end Shadow713.Host
