import Submission.Upper.IntervalDefs

/-! # The represented physical batch

`graph` has exactly the switched short edges and the steps on the represented
long links, on the *original* role type (unused positions are isolated).
`shape` classifies this graph, with an arm leaving each incident batch hub;
`Out` duplicates only the internal backbone edges, not terminal credits. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

def roles : Finset (Role a k) := univ.image (B.place hk)
def roots : Finset (Role a k) := univ.image (B.labelName hk)
def hubs : Finset (Role a k) := B.inside.image hub

@[simp] theorem mem_roles {v : Role a k} : v ∈ B.roles hk ↔ ∃ p, B.place hk p = v := by simp [roles]
@[simp] theorem mem_roots {v : Role a k} : v ∈ B.roots hk ↔ ∃ p, B.labelName hk p = v := by simp [roots]
@[simp] theorem mem_hubs {v : Role a k} : v ∈ B.hubs ↔ ∃ i ∈ B.inside, hub i = v := mem_image
@[simp] theorem hub_mem_hubs {i : Hubs h} : hub (a:=a) (k:=k) i ∈ B.hubs ↔ i ∈ B.inside := by simp [hubs]

theorem roots_subset_roles : B.roots (a:=a) hk ⊆ B.roles hk := by
  intro v hv; obtain ⟨p,rfl⟩ := (B.mem_roots hk).mp hv; exact (B.mem_roles hk).mpr ⟨.inl p,rfl⟩
theorem hubs_subset_roles : B.hubs ⊆ B.roles (a:=a) hk := by
  intro v hv; obtain ⟨i,hi,rfl⟩ := B.mem_hubs.mp hv; exact (B.mem_roles hk).mpr ⟨.inr (.inl ⟨i,hi⟩),rfl⟩

@[simp] theorem card_hubs : (B.hubs (a:=a) (k:=k)).card = B.u :=
  card_image_of_injective _ (fun _ _ eq ↦ Sum.inl.inj (Sum.inr.inj eq))
@[simp] theorem card_roots : (B.roots (a:=a) hk).card = B.z a + 1 := by
  rw [roots,card_image_of_injective _ (B.labelName_injective hk),card_univ,Fintype.card_sum]
  simp only [Fintype.card_coe,z]; have := B.internal_add_one; unfold u at this; omega
@[simp] theorem card_roles : (B.roles (a:=a) hk).card = k * B.z a + B.u + 1 := by
  rw [roles,card_image_of_injective _ (B.place_injective hk),card_univ]
  simp only [Pos,Label,Long,BH,Core,TT,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  have hr : B.inside.card + (B.terms a).card = B.z a+1 := by
    have := B.internal_add_one; unfold u at this; unfold z; omega
  rw [hr]; change B.z a + 1 + (B.u + B.z a * (k-1)) = _
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega); simp; ring

theorem leftNear_pos (p : B.left) : B.leftNear (a:=a) p hk = atPos (.inl (B.leftEdge p)) (k-1) := by
  unfold leftNear; rw [← atPos_mid]; congr 1; change k-2+1 = k-1; omega
theorem rightNear_pos (p : B.right) : B.rightNear (a:=a) p hk = atPos (.inl (B.rightEdge p)) 1 :=
  (atPos_mid _ (firstMid hk)).symm

theorem shortName_adj (i : Hubs h) : (template a k).Adj (hub i) (B.shortName hk i) := by
  unfold shortName; split <;> rename_i p
  · obtain ⟨rfl,hl⟩ := p
    have he := step_adj (a:=a) (.inl (B.leftEdge hl)) (show k-1 < k by omega)
    simpa only [B.leftNear_pos hk,show k-1+1=k by omega,atPos_end _ (by omega : 0 < k),dst,succ_leftEdge] using he.symm
  · split <;> rename_i q
    · obtain ⟨rfl,hr⟩ := q
      simpa only [B.rightNear_pos hk,atPos_zero,src,castSucc_rightEdge] using
        step_adj (a:=a) (.inl (B.rightEdge hr)) (show 0 < k by omega)
    · exact short_adj _

/-- Exactly one forward copy of each represented edge, with physical labels. -/
def drawn (x y : Role a k) : Prop :=
  (∃ i : B.BH, x = hub i.val ∧ y = B.shortName hk i.val) ∨
  ∃ (w : B.Long a) (j : Fin k), x = atPos (B.wire w) j ∧ y = atPos (B.wire w) (j.val+1)

instance decDrawn (x y : Role a k) : Decidable (B.drawn hk x y) :=
  @instDecidableOr _ _ (@Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) _)
    (@Fintype.decidableExistsFintype _ _ (fun _ ↦ @Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) _) _)

theorem physical_drawn {x y : Role a k} (he : B.drawn hk x y) : (template a k).Adj x y := by
  rcases he with ⟨i,rfl,rfl⟩ | ⟨w,j,rfl,rfl⟩
  · exact B.shortName_adj hk _
  · exact step_adj _ j.isLt

def graph : SimpleGraph (Role a k) where
  Adj x y := B.drawn hk x y ∨ B.drawn hk y x
  symm.symm _ _ := Or.symm
  loopless.irrefl _ hx := (B.physical_drawn hk (hx.elim id id)).ne rfl

instance decGraphAdj : DecidableRel (B.graph (a:=a) hk).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (B.drawn hk x y ∨ B.drawn hk y x))

theorem physical : B.graph (a:=a) hk ≤ template a k := fun _ _ h ↦
  h.elim (B.physical_drawn hk) (fun he ↦ (B.physical_drawn hk he).symm)

/-- Internal links have both directions (`false` means forward); every true
terminal slot, including a borrowed one, has only its outgoing direction. -/
abbrev Out (a : Hubs h → ℕ) := (B.Core × Bool) ⊕ B.TT a

def straight (w : B.Long a) : Segment (B.graph (a:=a) hk) k :=
  Segment.ofSeq (atPos (B.wire w)) (fun _ hi _ hj eq ↦ atPos_inj _ (by omega) hi hj eq)
    (fun j hj ↦ Or.inl (Or.inr ⟨w,⟨j,hj⟩,rfl,rfl⟩))

def backward (w : B.Long a) : Segment (B.graph (a:=a) hk) k :=
  Segment.ofSeq (fun j ↦ atPos (B.wire w) (k-j))
    (fun i hi j hj eq ↦ by have := atPos_inj _ (by omega) (Nat.sub_le ..) (Nat.sub_le ..) eq; omega)
    (fun i hi ↦ by
      refine Or.inr <| Or.inr ⟨w,⟨k-(i+1),by omega⟩,rfl,?_⟩
      exact congrArg (atPos (B.wire w)) (by dsimp; omega))

def outArm : B.Out a → Segment (B.graph (a:=a) hk) k
  | .inl (i,false) => B.straight hk (.inl i)
  | .inl (i,true) => B.backward hk (.inl i)
  | .inr t => B.straight hk (.inr t)

@[simp] theorem get_straight (w : B.Long a) {j : ℕ} (hj : j ≤ k) :
    (B.straight hk w).get j = atPos (B.wire w) j := Segment.get_ofSeq hj
@[simp] theorem get_backward (w : B.Long a) {j : ℕ} (hj : j ≤ k) :
    (B.backward hk w).get j = atPos (B.wire w) (k-j) := Segment.get_ofSeq hj

/-- Total role function for `Shape.short`; only the values on hubs matter. -/
def shortAt : Role a k → Role a k
  | .inr (.inl i) => B.shortName hk i
  | v => v

@[simp] theorem shortAt_hub (i : Hubs h) : B.shortAt (a:=a) hk (hub i) = B.shortName hk i := rfl

theorem wire_src (w : B.Long a) : src (B.wire w) ∈ B.inside := by
  cases w with
  | inl i => exact B.core_src i
  | inr t => change src (B.termWire t.val) ∈ _; rw [src_termWire]; exact B.mem_terms.mp t.property

theorem term_root (t : B.TT a) : B.termName t.val ∈ B.roots hk := (B.mem_roots hk).mpr ⟨.inr t,rfl⟩
include hk in
theorem term_not_hub (t : B.TT a) : B.termName (k:=k) t.val ∉ B.hubs := by
  intro hh; obtain ⟨i,hi,eq⟩ := B.mem_hubs.mp hh; exact B.label_ne_hub hk (.inr t) ⟨i,hi⟩ eq.symm

theorem short_root {i : Hubs h} (hi : i ∈ B.inside) : B.shortName (a:=a) hk i ∈ B.roots hk :=
  (B.mem_roots hk).mpr ⟨.inl ⟨i,hi⟩,rfl⟩

theorem pos_mem (w : B.Long a) {j : ℕ} (hj : j ≤ k) : atPos (B.wire w) j ∈ B.roles hk := by
  by_cases h0 : j = 0
  · subst j; rw [atPos_zero]; exact B.hubs_subset_roles hk (B.hub_mem_hubs.mpr (B.wire_src w))
  by_cases he : j = k
  · subst j; rw [atPos_end _ (by omega)]; cases w with
    | inl i => exact B.hubs_subset_roles hk (B.hub_mem_hubs.mpr (B.core_dst i))
    | inr t => exact B.roots_subset_roles hk (B.term_root hk t)
  let i : Fin (k-1) := ⟨j-1,by omega⟩
  have eq : i.val+1 = j := by dsimp [i]; omega
  rw [← eq,atPos_mid]; exact (B.mem_roles hk).mpr ⟨.inr (.inr (w,i)),rfl⟩

private theorem fresh_at (i : B.BH) (w : B.Long a) {j : ℕ} (hj : j ≤ k) :
    B.shortName hk i.val ≠ atPos (B.wire w) j := by
  by_cases h0 : j = 0
  · subst j; rw [atPos_zero]; exact B.label_ne_hub hk (.inl i) ⟨_,B.wire_src w⟩
  by_cases he : j = k
  · subst j; rw [atPos_end _ (by omega)]; cases w with
    | inl c => exact B.label_ne_hub hk (.inl i) ⟨_,B.core_dst c⟩
    | inr t => exact fun eq ↦ Sum.inl_ne_inr (B.labelName_injective hk (a₁:=.inl i) (a₂:=.inr t) eq)
  let b : Fin (k-1) := ⟨j-1,by omega⟩
  have eq : b.val+1 = j := by dsimp [b]; omega
  rw [← eq,atPos_mid]; exact B.short_ne_mid hk _ _ _

/-- Nominal source, and physical stop (a batch hub or a prescribed label). -/
def origin : B.Out a → B.BH
  | .inl (i,false) => ⟨(B.coreEdge i).castSucc,B.core_src i⟩
  | .inl (i,true) => ⟨(B.coreEdge i).succ,B.core_dst i⟩
  | .inr t => ⟨t.val.1,B.mem_terms.mp t.property⟩

def stop : B.Out a → Role a k
  | .inl (i,false) => hub (B.coreEdge i).succ
  | .inl (i,true) => hub (B.coreEdge i).castSucc
  | .inr t => B.termName t.val

@[simp] theorem out_zero (c : B.Out a) : (B.outArm hk c).get 0 = hub (B.origin c).val := by
  rcases c with ⟨i,_|_⟩ | t
  · simp [outArm,wire,origin,src]
  · simp [outArm,wire,origin,dst,atPos_end _ (by omega : 0 < k)]
  · simp [outArm,wire,origin]
@[simp] theorem out_end (c : B.Out a) : (B.outArm hk c).get k = B.stop c := by
  rcases c with ⟨i,_|_⟩ | t <;>
    simp [outArm,wire,stop,termName,src,dst,atPos_end _ (by omega : 0 < k)]

def shape : Shape (B.graph (a:=a) hk) (B.Out a) k where
  roles := B.roles hk
  hubs := B.hubs
  roots := ↑(B.roots (a:=a) hk)
  short := B.shortAt hk
  arm := B.outArm hk
  hub_role := B.hubs_subset_roles hk
  short_root := by rintro _ hv; obtain ⟨i,hi,rfl⟩ := B.mem_hubs.mp hv; exact B.short_root hk hi
  short_role := by rintro _ hv; obtain ⟨i,hi,rfl⟩ := B.mem_hubs.mp hv; exact B.roots_subset_roles hk (B.short_root hk hi)
  short_edge := by rintro _ hv; obtain ⟨i,hi,rfl⟩ := B.mem_hubs.mp hv; exact Or.inr (Or.inl ⟨⟨i,hi⟩,rfl,rfl⟩)
  arm_role := by
    rintro (⟨i,_|_⟩ | t) j hj <;> simp only [outArm,get_straight,get_backward,hj] <;> apply B.pos_mem hk <;> omega
  arm_src := by intro c; rw [out_zero]; exact B.hub_mem_hubs.mpr (B.origin c).property
  arm_dst := by
    intro c; rw [out_end]; rcases c with ⟨i,_|_⟩ | t
    · exact Or.inl (B.hub_mem_hubs.mpr (B.core_dst i))
    · exact Or.inl (B.hub_mem_hubs.mpr (B.core_src i))
    · exact Or.inr (B.term_root hk t)
  reverse_incidence := by
    intro c hc; rw [out_end] at hc; rcases c with ⟨i,_|_⟩ | t
    · exact ⟨.inl (i,true),fun j hj ↦ by simp [outArm,hj]⟩
    · exact ⟨.inl (i,false),fun j hj ↦ by simp [outArm,hj,Nat.sub_sub_self hj]⟩
    · exact False.elim (B.term_not_hub hk t hc)
  fresh_short := by
    intro c j hj; rw [out_zero,shortAt_hub]; rcases c with ⟨i,_|_⟩ | t <;>
      simp only [outArm,get_straight,get_backward,hj] <;> apply B.fresh_at hk <;> omega
  cover := by
    intro v hv; obtain ⟨p,rfl⟩ := (B.mem_roles hk).mp hv
    rcases p with v | i | ⟨c|t,j⟩
    · exact Or.inl ((B.mem_roots hk).mpr ⟨v,rfl⟩)
    · exact Or.inr (Or.inl (B.hub_mem_hubs.mpr i.property))
    · exact Or.inr (Or.inr ⟨.inl (c,false),j.val+1,by omega,by simp [outArm,show j.val+1 ≤ k by omega,place]⟩)
    · exact Or.inr (Or.inr ⟨.inr t,j.val+1,by omega,by simp [outArm,show j.val+1 ≤ k by omega,place]⟩)

@[simp] theorem shape_roles : (B.shape (a:=a) hk).roles = B.roles hk := rfl
@[simp] theorem shape_hubs : (B.shape (a:=a) hk).hubs = B.hubs := rfl
@[simp] theorem shape_roots : (B.shape (a:=a) hk).roots = ↑(B.roots (a:=a) hk) := rfl
@[simp] theorem shape_short (v : Role a k) : (B.shape hk).short v = B.shortAt hk v := rfl
@[simp] theorem shape_arm (c : B.Out a) : (B.shape hk).arm c = B.outArm hk c := rfl

theorem next_iff {x y : Role a k} : (B.shape hk).Next x y ↔ ∃ c : B.Out a, hub (B.origin c).val = x ∧ B.stop c = y := by
  simp [Shape.Next]

end Erdos571.Hub.Interval
