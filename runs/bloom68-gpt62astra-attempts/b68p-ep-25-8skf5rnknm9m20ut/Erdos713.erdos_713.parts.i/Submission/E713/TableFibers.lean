import Submission.E713.TableLift

/-! # Counting fixed-prefix fibers in both directions along the path -/
namespace E713.Table
open Finset SimpleGraph
open scoped Classical
noncomputable section

lemma card_cover {α β : Type*} (s : Finset α) (t : Finset β) (f : β → Finset α) {K : ℕ}
    (cover : ∀ x ∈ s, ∃ y ∈ t, x ∈ f y) (cap : ∀ y ∈ t, (f y).card ≤ K) : s.card ≤ t.card*K := by
  calc s.card ≤ (t.biUnion f).card := card_le_card fun x hx ↦ mem_biUnion.mpr (cover x hx)
       _ ≤ ∑ y ∈ t, (f y).card := card_biUnion_le
       _ ≤ ∑ _ ∈ t, K := sum_le_sum cap
       _ = _ := by simp

namespace Menu
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (M : Menu G)

def bundle (h : Roots V) := univ.filter fun x ↦ M.clean x ∧ M.roots x = h
private def src (i : Fin 4) (j : Fin 3) := if j.castSucc < i then j.succ else j.castSucc
private def dst (i : Fin 4) (j : Fin 3) := if j.castSucc < i then j.castSucc else j.succ

private lemma propagate (i : Fin 4) (p : Fin 4 → Prop) (h : p i)
    (step : ∀ j, p (src i j) → p (dst i j)) : ∀ k, p k := by
  have a := step 0; have b := step 1; have c := step 2
  intro k; fin_cases i <;> fin_cases k <;> simp_all [src,dst,Fin.lt_def]

/-- Orient the three prefix edges outwards from state `i`. Each new state
is encoded by its index among the outputs of the parent and the fixed
root on that edge. No closing-edge choice enters this encoding. -/
lemma slice_bound {B : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B)
    (h : Roots V) (i : Fin 4) (S : Finset V) :
    ((M.bundle h).filter fun x ↦ x i ∈ S).card ≤ S.card * B^3 := by
  let F := (M.bundle h).filter fun x ↦ x i ∈ S
  let e (a c : V) : M.out a c ↪ Fin B := (Function.Embedding.nonempty_of_card_le (by simpa using hB a c)).some
  have mem (x : F) (j : Fin 3) : x.val (dst i j) ∈ M.out (x.val (src i j)) (h j) := by
    obtain ⟨hh,_⟩ := mem_filter.mp x.property
    obtain ⟨cx,r⟩ := (mem_filter.mp hh).2
    rw [← r]; have hn : j.succ = j.castSucc+1 := by fin_cases j <;> rfl
    have hp := M.picked 0 (cx.1 j.castSucc); rw [← hn] at hp
    dsimp only [src,dst,roots]; split <;> first | exact M.turn hp | exact M.turn (M.swap hp)
  let tag (a c b : V) := if hb : b ∈ M.out a c then ((e a c ⟨b,hb⟩ : Fin B) : ℕ) else B
  let code (x : F) : S × (Fin 3 → Fin B) := (⟨x.val i,(mem_filter.mp x.property).2⟩,
    fun j ↦ e _ _ ⟨_,mem x j⟩)
  have ci : Function.Injective code := by
    intro x y eq
    have hi := congrArg (fun p : S × (Fin 3 → Fin B) ↦ (p.1 : V)) eq
    apply Subtype.ext; apply funext; apply propagate i (fun k ↦ x.val k = y.val k) hi
    intro j hsrc
    have he := congrArg (fun p : S × (Fin 3 → Fin B) ↦ (p.2 j).val) eq
    have he' : tag (x.val (src i j)) (h j) (x.val (dst i j)) = tag (y.val (src i j)) (h j) (y.val (dst i j)) := by
      simpa only [tag,dif_pos (mem x j),dif_pos (mem y j)] using he
    rw [hsrc] at he'; have hx := hsrc ▸ mem x j
    simp only [tag,dif_pos hx,dif_pos (mem y j)] at he'
    exact congrArg Subtype.val ((e _ _).injective (Fin.ext he'))
  change F.card ≤ _; simpa using Fintype.card_le_of_injective code ci

lemma blocked {B D : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B) (hD : ∀ a, G.degree a ≤ D)
    (h : Roots V) (x : States V) : ((M.bundle h).filter fun y ↦ M.conflict x y).card ≤ 768*((1+D)*B^3) := by
  let I := Fin 2 × Fin 2 × Slot × Off
  let z (p : I) := M.label p.1 x p.2.2.1
  let i (v : Off) : Fin 4 := v.elim id Prod.fst
  let S (p : I) : Finset V := match p.2.2.2 with
    | .inl _ => {z p}
    | .inr _ => G.neighborFinset (z p)
  let f (p : I) := (M.bundle h).filter fun y ↦ y (i p.2.2.2) ∈ S p
  have cover (y) (hy : y ∈ (M.bundle h).filter fun y ↦ M.conflict x y) : ∃ p ∈ (univ : Finset I), y ∈ f p := by
    obtain ⟨hm,⟨t,s,u,v,eq⟩⟩ := mem_filter.mp hy
    refine ⟨(t,s,u,v),mem_univ _,mem_filter.mpr ⟨hm,?_⟩⟩
    cases v with
    | inl j => exact mem_singleton.mpr eq.symm
    | inr v =>
      change y v.1 ∈ G.neighborFinset (M.label t x u)
      rw [eq]; exact (G.mem_neighborFinset ..).mpr (((M.wit_spec _ ((mem_filter.mp hm).2.1.1 v.1)).2 v.2).1)
  have cap (p : I) (_ : p ∈ univ) : (f p).card ≤ (1+D)*B^3 := by
    apply (M.slice_bound hB ..).trans; apply Nat.mul_le_mul_right
    rcases p with ⟨t,s,u,j|v⟩
    · simp [S]
    · exact (by simpa [S] using (hD (M.label t x u)).trans (Nat.le_add_left D 1))
  simpa [I,Slot,LocalSlot,Off] using card_cover _ _ f cover cap

/-- Count ordered pairs of clean cycles in the same fiber. Charging both
orders lets the restricted end of the collision always be a noncolor. -/
lemma bundle_bound (hf : J.Free G) {B D : ℕ} (hB : ∀ a b, (M.out a b).card ≤ B)
    (hD : ∀ a, G.degree a ≤ D) (h : Roots V) : (M.bundle h).card ≤ 1536*((1+D)*B^3) := by
  let F := M.bundle h
  let C := 768*((1+D)*B^3)
  have hit (x) (hx : x ∈ F) : F.card ≤ (F.filter fun y ↦ M.conflict x y).card + (F.filter fun y ↦ M.conflict y x).card := by
    apply le_trans _ (card_union_le ..); apply card_le_card; intro y hy
    obtain ⟨cx,rx⟩ := (mem_filter.mp hx).2; obtain ⟨cy,ry⟩ := (mem_filter.mp hy).2
    rcases M.clean_collision hf cx cy (rx.trans ry.symm) with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,hh⟩)
  have sub : ∑ x ∈ F, (F.filter fun y ↦ M.conflict x y).card ≤ F.card*C := by simpa using sum_le_sum (s := F) (fun x _ ↦ M.blocked hB hD h x)
  have he : (∑ x ∈ F, (F.filter fun y ↦ M.conflict y x).card) = ∑ x ∈ F, (F.filter fun y ↦ M.conflict x y).card := by simp only [card_filter]; rw [sum_comm]
  have hh := sum_le_sum hit
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,he] at hh
  have hsq : F.card * F.card ≤ F.card * (2*C) := by nlinarith only [hh,sub]
  by_cases hz : F.card = 0
  · change F.card ≤ _; rw [hz]; exact Nat.zero_le _
  · have := Nat.le_of_mul_le_mul_left hsq (Nat.pos_of_ne_zero hz)
    change F.card ≤ _; exact this.trans_eq (by dsimp [C]; ring)

end Menu
end
end E713.Table
