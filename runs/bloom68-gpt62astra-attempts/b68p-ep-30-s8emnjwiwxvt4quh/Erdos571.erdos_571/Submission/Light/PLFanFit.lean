import Submission.Light.PLFan

/-! # Compiling the fan rows to the fixed `Fits` API -/
namespace PP.PL
open Finset SimpleGraph Filter
noncomputable section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m B : ℕ} {z : V}

/-- A bounded set hits few distinct hubs: at any prescribed midpoint there
are at most B possible hubs, by the z--hub--midpoint test. -/
theorem Bouquet.avoid (P : Bouquet G B z m) (hz : P.X⊆G.neighborFinset z) (F : Finset V)
    (hc : F.card*(1+m*B) < P.X.card) : ∃ x∈P.X, x∉F ∧ ∀ j, P.mids x j ∉ F := by
  let bad j := P.X.filter fun x => P.mids x j ∈ F
  have hb (j) : (bad j).card ≤ F.card*B := by
    apply card_le_preimages P.X F (fun x => P.mids x j)
    intro v _
    by_cases hh : codeg G z v≤B
    · apply le_trans _ hh; apply card_le_card
      intro x hx; obtain ⟨hx,h⟩ := mem_slice.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset ..).mp (hz hx),h ▸ (mem_rays.mp (P.mem x hx j)).1.symm⟩
    · have hem : slice P.X (fun x => P.mids x j) v = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro x hx; obtain ⟨hx2,rfl⟩ := mem_slice.mp hx; exact hh (mem_rays.mp (P.mem x hx2 j)).2.2.2.2.1)
      simp [hem]
  have hsum : (univ.biUnion bad).card ≤ m*(F.card*B) := card_biUnion_le.trans (by simpa using sum_le_sum (s := univ) (fun i _ => hb i))
  by_contra! h
  have hs : P.X⊆F ∪ univ.biUnion bad := by
    intro x hx; by_cases hf : x∈F
    · exact mem_union_left _ hf
    obtain ⟨j,hj⟩ := h x hx hf
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩)
  have := (card_le_card hs).trans (card_union_le ..); nlinarith only [this,hc,hsum]

inductive Slot (m : ℕ) where
  | hub | direct | mid (i : Fin m) | tip (i : Fin m)
  deriving DecidableEq

def Slot.pos (lo : ℕ) : Slot m → Pos
  | .hub => .hub lo | .direct => .direct lo | .mid j => .mid (.arm lo j) 1 | .tip j => .tip lo j

def Slot.val (P : Bouquet G B z m) (x : V) : Slot m → V
  | .hub => x | .direct => z | .mid j => P.mids x j | .tip j => P.tips j

def Bouquet.place (P : Bouquet G B z m) (x : V) : Pos → V
  | .hub _ => x | .tip _ j => if h : j < m then P.tips ⟨j,h⟩ else z
  | .mid (.arm _ j) _ => if h : j < m then P.mids x ⟨j,h⟩ else z | _ => z

@[simp] lemma at_slot (P : Bouquet G B z m) (x : V) (lo : ℕ) (a : Slot m) :
    P.place x (a.pos lo) = a.val P x := by cases a <;> simp [Slot.pos,Bouquet.place,Slot.val]

lemma row_injective (P : Bouquet G B z m) {x : V} (hx : x∈P.X) (ha : G.Adj z x)
    (col : V → Bool) (hc : Proper G col) : Function.Injective (fun a : Slot m => a.val P x) := by
  have f (i) := mem_rays.mp (P.mem x hx i)
  have h1 (i) : col (P.tips i)=col x := by
    have h₂ := hc (f i).1; have h₃ := hc (f i).2.1
    cases e : col x <;> cases e' : col (P.mids x i) <;> cases e'' : col (P.tips i) <;> simp_all
  have hn (i j) : P.tips i ≠ P.mids x j := fun he => hc (f j).1 ((h1 i).symm.trans (congrArg col he))
  have hd (i) : P.tips i ≠ z := fun he => hc ha ((congrArg col he).symm.trans (h1 i))
  rintro (a|a|i|i) (b|b|j|j) h <;> simp only [Slot.val] at h
  all_goals first | rfl | exact congrArg _ ((P.inj x hx) h) | exact congrArg _ (P.tips.injective h) |
    exact False.elim (ha.ne h) | exact False.elim (ha.ne.symm h) | exact False.elim ((f _).1.ne h) |
    exact False.elim ((f _).1.ne.symm h) | exact False.elim ((f _).2.2.1 h) | exact False.elim ((f _).2.2.1 h.symm) |
    exact False.elim ((f _).2.2.2.1 h) | exact False.elim ((f _).2.2.2.1 h.symm) |
    exact False.elim (hn _ _ h) | exact False.elim (hn _ _ h.symm) | exact False.elim (hd _ h) | exact False.elim (hd _ h.symm)

private lemma star_links (T : Page) (hhi : T.hi=T.lo+1) :
    T.hubs={T.lo} ∧ T.links=(range (T.m T.lo)).image (Link.arm T.lo) := by
  have hh : T.hubs={T.lo} := by ext; simp [Page.hubs,hhi]
  exact ⟨hh,by simp [Page.links,hhi,hh]⟩

private lemma slot_cover (T : Page) (hhi : T.hi=T.lo+1) (hk : T.k=2) {p : Pos} (hp : p∈T.vertices) :
    ∃ a : Slot (T.m T.lo), a.pos T.lo=p := by
  obtain ⟨hh,hl⟩ := star_links T hhi
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with h|h
    · have he : p=.direct T.lo := by simpa [hh] using h
      exact ⟨.direct,he.symm⟩
    · have h' : p∈(range (T.m T.lo)).image (Pos.tip T.lo) := by simpa [hh] using h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h'; exact ⟨.tip ⟨j,mem_range.mp hj⟩,rfl⟩
  · rcases mem_union.mp h with h|h
    · have he : p=.hub T.lo := by simpa [hh] using h
      exact ⟨.hub,he.symm⟩
    · obtain ⟨l,hl',hs⟩ := mem_biUnion.mp h; rw [hl] at hl'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl'; obtain ⟨s,hs2,rfl⟩ := mem_image.mp hs
      have he : s=1 := by obtain ⟨_,_⟩ := mem_Ico.mp hs2; omega
      subst s; exact ⟨.mid ⟨j,mem_range.mp hj⟩,rfl⟩

private lemma slot_root (T : Page) (hhi : T.hi=T.lo+1) (a : Slot (T.m T.lo)) :
    a.pos T.lo ∈ T.roots ↔ (a.pos T.lo).Root := by
  obtain ⟨hh,_⟩ := star_links T hhi
  cases a <;> simp [Slot.pos,Page.roots,hh]

private theorem compile_fan {T : Page} (hhi : T.hi=T.lo+1) (hk : T.k=2) {t : ℕ}
    (col : V → Bool) (hc : Proper G col) (b : Bool) (P : Bouquet G B z (T.m T.lo))
    (hz : P.X⊆G.neighborFinset z) (hc' : ∀ x∈P.X, col x=b)
    (big : t*(T.roots.card+T.vertices.card)*(1+T.m T.lo*B) < P.X.card) : Oriented T t G col b := by
  obtain ⟨x₀,h₀⟩ := P.live
  have hV (p) (hp : p∈T.vertices) := slot_cover T hhi hk hp
  have hr (p) (hp : p∈T.roots) : p.Root := by
    obtain ⟨a,rfl⟩ := hV p (mem_union_left _ hp); exact (slot_root T hhi a).mp hp
  have hInj (x) (hx : x∈P.X) : Set.InjOn (P.place x) T.vertices := by
    intro a ha b hb h
    obtain ⟨i,rfl⟩ := hV a ha; obtain ⟨j,rfl⟩ := hV b hb
    exact congrArg (Slot.pos T.lo) (row_injective P hx ((G.mem_neighborFinset ..).mp (hz hx)) col hc (by simpa using h))
  apply assemble T.roots (fun _ => P.place x₀)
  · intro p hp h; obtain ⟨a,rfl⟩ := hV p hp; exact (slot_root T hhi a).mpr h
  · intro i j a ha p hp; exact ⟨fun h => ⟨hInj _ h₀ (mem_union_left _ ha) (mem_union_left _ hp) h,Or.inr (hr a ha)⟩,fun h => congrArg _ h.1⟩
  intro i F hF
  obtain ⟨x,hx,hxF,hmF⟩ := P.avoid hz F ((Nat.mul_le_mul_right _ hF).trans_lt big)
  obtain ⟨hh,hl⟩ := star_links T hhi
  refine ⟨P.place x,?_,hc' x hx,hInj x hx,?_,?_⟩
  · intro e he; rcases mem_union.mp he with he|he
    · have h : e=(.hub T.lo,.direct T.lo) := by simpa [hh] using he
      exact h ▸ ((G.mem_neighborFinset ..).mp (hz hx)).symm
    · obtain ⟨l,hl',hs⟩ := mem_biUnion.mp he; rw [hl] at hl'
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hl'; obtain ⟨s,hs2,rfl⟩ := mem_image.mp hs
      let r : Fin (T.m T.lo) := ⟨j,mem_range.mp hj⟩
      have hf := mem_rays.mp (P.mem x hx r)
      have h' := mem_range.mp hs2; rw [hk] at h'; interval_cases s
      · simpa [hk,Bouquet.place,Link.atPos,r,mem_range.mp hj] using hf.1
      · simpa [hk,Bouquet.place,Link.atPos,r,mem_range.mp hj] using hf.2.1
  · intro p hp; have h := hr p hp
    cases p <;> simp_all [Bouquet.place,Pos.Root]
  · intro p hp hn; obtain ⟨a,rfl⟩ := hV p hp
    rw [slot_root T hhi] at hn; rw [at_slot]
    cases a <;> simp_all [Slot.pos,Slot.val]

/-- For one hub, every proper extra-pin obstruction at k=2 is already
controlled by a length-two test. This proves the full hereditary oriented
bound for arbitrary numbers of arms and arbitrary positive powers. -/
theorem light_fan (T : Page) (hhi : T.hi=T.lo+1) (hk : T.k=2) (β : ℝ) (hb : 0≤β) (hB : T.Budget β) : LightBound T β := by
  let m := T.m T.lo
  have hp : T.p=m := by simp [Page.p,(star_links T hhi).1,hhi,m]
  have he : T.e=2*m+1 := by simp [Page.e,hhi,hk,hp,Nat.add_comm]
  have hscale := hB T.lo T.hi le_rfl (by omega) le_rfl
  change (T.p:ℝ) ≤ β*T.e at hscale; rw [hp,he] at hscale
  apply (lightBound_iff T β).mpr; intro t ht K hK c hc
  obtain ⟨H,hH,hs⟩ := stems hb hc K hK
  let J (B : ℕ) := t*(T.roots.card+T.vertices.card)*(1+m*B)
  let A (B : ℕ) := H*(2*H*(B+1))^m*J B
  filter_upwards [hs,eventually_degree hb K (fun _ => 4*H*m*K+1),compare_scale (by omega : 0<2*m+1) hscale K 1 A] with w hw hd hu
  intro dens
  obtain ⟨z,X,hX,hdX,hr⟩ := hw dens
  obtain ⟨P,hPX,hP⟩ := bouquet_many w.G z X (by omega) w.deg hdX (fun x hx => (hr x hx).2) (by omega : 4*H*m*K≤w.d)
  apply compile_fan hhi hk w.col w.proper w.b P (hPX.trans hX) (fun x hx => (hr x (hPX hx)).1)
  change J w.B < P.X.card
  by_contra! hj
  have hx := Nat.mul_le_mul_right w.n (hP.trans (Nat.mul_le_mul_left _ hj))
  rw [Fintype.card_fin] at hx
  exact (not_le_of_gt hu) (by simpa [A,mul_pow,pow_succ w.n m,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hx)

end
end PP.PL
