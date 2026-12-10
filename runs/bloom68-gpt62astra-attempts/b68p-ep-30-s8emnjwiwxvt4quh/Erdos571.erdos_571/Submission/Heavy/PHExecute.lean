import Submission.Heavy.PHLanes

namespace PP.PH
open Finset Function
noncomputable section
open Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {r N s : ℕ} (A : Arena G r N)
include A

private lemma basicBlock (F : Finset V) (c : V) (hc : c ∉ F) (U : Fin s → Finset V)
    (hu : ∀ i, N ≤ (U i).card) (hN : F.card+2*s+2 ≤ N) :
    ∃ b : Atom s ↪ V, (∀ a, b a ∉ F) ∧ b none = c ∧ ∀ i, b (atom i .main) ∈ U i := by
  obtain ⟨h,hh⟩ := select (insert c F) U (fun i => by have := card_insert_le c F; have := hu i; omega)
  obtain ⟨b,hb,he,hh',_⟩ := finishBlock F c hc h (fun i => by have := (hh i).2; simp_all)
    (fun _ => A.W) (fun _ => by have := A.large; omega)
  exact ⟨b,hb,he,fun i => hh' i ▸ (hh i).1⟩

private lemma starBlock (hs : 0 < s) (u : Fin (r*s) → V) (hu : ∀ i, u i ∈ A.W)
    (F : Finset V) (hN : F.card+2*s+2 ≤ N) :
    ∃ e : Fin s ↪ Fin (r*s), ∃ b : Atom s ↪ V, (∀ a, b a ∉ F) ∧ ∀ i,
      b (atom i .main) ∈ A.W ∧ G.Adj (u (e i)) (b (atom i .via)) ∧
      G.Adj (b (atom i .via)) (b (atom i .main)) ∧ G.Adj (b (atom i .main)) (b none) := by
  obtain ⟨c,hc,Y,hy,hY⟩ := A.route s hs u hu F (by omega)
  obtain ⟨h,hh⟩ := select (∅ : Finset V) (fun _ : Fin s => Y) (fun _ => by simp; omega)
  choose S hS hPair using fun i => (hY _ (hh i).1).2.2.2
  obtain ⟨e,he⟩ := select ∅ S (by simpa using hS)
  choose M hM hMem using fun i => A.lift (hPair i _ (he i).1)
  have hA i := hY _ (hh i).1
  obtain ⟨b,hb,bc,bh,bm⟩ := finishBlock F c hc h (fun i => ⟨(hA i).2.1,(hA i).2.2.1.ne⟩)
    M (fun i => by have := hM i; omega)
  refine ⟨e,b,hb,fun i => ?_⟩
  rw [bh,bc]; exact ⟨(hA i).1,(hMem i _ (bm i)).1,(hMem i _ (bm i)).2.1,(hA i).2.2.1⟩

private lemma forkBlock (hs : 0 < s) (u : Fin (r*s) → V) (hu : ∀ i, u i ∈ A.W)
    (F : Finset V) (hN : F.card+2*s+2 ≤ N) :
    ∃ e : Fin s ↪ Fin (r*s), ∃ b : Atom s ↪ V, (∀ a, b a ∉ F) ∧ ∀ i,
      A.rich (b (atom i .main)) ∧ G.Adj (u (e i)) (b (atom i .main)) ∧ G.Adj (b (atom i .main)) (b none) := by
  obtain ⟨_,_,Y,hy,hY⟩ := A.route s hs u hu F (by omega)
  obtain ⟨y,hy'⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨_,hyF,_,S,hS,hPair⟩ := hY y hy'
  obtain ⟨e,he⟩ := select ∅ (fun _ : Fin s => S) (fun _ => by simpa using hS)
  choose M hM hMem using fun i => A.lift (hPair _ (he i).1)
  obtain ⟨b,hb,by',bm⟩ := basicBlock A F y hyF M hM hN
  refine ⟨e,b,hb,fun i => ?_⟩
  rw [by']; have h := hMem i _ (bm i); exact ⟨h.2.2,h.1,h.2.1⟩

private lemma budBlock (u : Fin s → V) (hu : ∀ i, A.rich (u i)) (F : Finset V)
    (hN : F.card+2*s+2 ≤ N) :
    ∃ b : Atom s ↪ V, (∀ a, b a ∉ F) ∧ ∀ i, b (atom i .main) ∈ A.W ∧ G.Adj (u i) (b (atom i .main)) := by
  have : 0 < (A.W \ F).card := by have := card_le_card_sdiff_add_card (s := A.W) (t := F); have := A.large; omega
  obtain ⟨c,hc⟩ := card_pos.mp this
  choose U hU hm using fun i => A.grow (hu i)
  obtain ⟨b,hb,_,hu'⟩ := basicBlock A F c (mem_sdiff.mp hc).2 U hU hN
  exact ⟨b,hb,fun i => hm i _ (hu' i)⟩

/-- Reservation cost, specified backwards; depends on the instruction list, not the host. -/
def need (r : ℕ) : List Job → ℕ → ℕ
  | [],_ => 2
  | _::l,s => need r l (r*s) + l.length*(2*(r*s)+1) + 2*s + 2

private theorem execute {l : List Job} (ho : Ordered l) (hr : 1 ≤ r) (hs : 0 < s)
    (cap : need r l s ≤ N) : Nonempty (Placed A l s) := by
  induction ho generalizing s with
  | base =>
    have hN : (∅ : Finset V).card + 2*s+2 ≤ N := by simp [need] at cap ⊢; omega
    obtain ⟨b,hb,bc,hm⟩ := basicBlock A ∅ A.z (by simp) (fun _ : Fin s => A.W) (fun _ => A.large) hN
    refine ⟨{f := fun _ => b, sep := ?_, site := ?_, adj := ?_}⟩
    · simp only [List.mem_singleton]; rintro _ rfl _ rfl _ _ he; exact ⟨rfl,b.injective he⟩
    · simp only [List.mem_singleton]; rintro _ rfl i; exact ⟨fun _ => hm i,by simp⟩
    · simp only [List.mem_singleton]; rintro _ rfl x hx
      simp only [arcs,List.mem_singleton] at hx; subst x
      refine ⟨rfl,rfl,fun i => ?_⟩; simpa [eval,atom,bc] using A.start _ (hm i)
  | @step l j hl hj hp hn ih =>
    simp only [need] at cap
    obtain ⟨P⟩ := ih (s := r*s) (Nat.mul_pos (by omega) hs) (by omega)
    have hN : P.used.card + 2*s+2 ≤ N := by have := P.card_used; omega
    have hne : parent j ≠ j := fun h => hn (h ▸ hp)
    cases j with
    | seed => exact (hne rfl).elim
    | star p m b v =>
      obtain ⟨e,b',hf,hh⟩ := starBlock A hs _ (fun i => (P.site hp i).1 hj.2) _ hN
      let Q := P.thin e
      refine ⟨Q.add hn b' (fun a h => hf a ?_) (fun i => ⟨fun _ => (hh i).1, by simp⟩) ?_⟩
      · obtain ⟨k,hk,x,_,hx⟩ := by simpa only [Placed.used,mem_biUnion,mem_image,List.mem_toFinset] using h
        exact hx ▸ P.mem_used hk (amap e x)
      · change p ≠ _ at hne
        simp [arcs,eval,hne,show p ∈ l from hp,Q,Placed.thin,atom,parent] at hh ⊢
        exact ⟨fun i => (hh i).2.1,fun i => (hh i).2.2.1,fun i => (hh i).2.2.2⟩
    | fork p a v =>
      obtain ⟨e,b',hf,hh⟩ := forkBlock A hs _ (fun i => (P.site hp i).1 hj.2) _ hN
      let Q := P.thin e
      refine ⟨Q.add hn b' (fun a h => hf a ?_) (fun i => ⟨by simp, fun _ => (hh i).1⟩) ?_⟩
      · obtain ⟨k,hk,x,_,hx⟩ := by simpa only [Placed.used,mem_biUnion,mem_image,List.mem_toFinset] using h
        exact hx ▸ P.mem_used hk (amap e x)
      · change p ≠ _ at hne
        simp [arcs,eval,hne,show p ∈ l from hp,Q,Placed.thin,atom,parent] at hh ⊢
        exact ⟨fun i => (hh i).2.1,fun i => (hh i).2.2⟩
    | bud p v =>
      let e := Fin.castLEEmb (show s ≤ r*s by simpa using Nat.mul_le_mul_right s hr)
      let Q := P.thin e
      obtain ⟨b',hf,hh⟩ := budBlock A _ (fun i => (Q.site hp i).2 hj.2) _
        (show Q.used.card + 2*s+2 ≤ N by
          have hh := Q.card_used
          have hle := Nat.mul_le_mul_left l.length (show 2*s+1 ≤ 2*(r*s)+1 by have := Nat.mul_le_mul_right s hr; omega)
          omega)
      refine ⟨Q.add hn b' hf (fun i => ⟨fun _ => (hh i).1,by simp⟩) ?_⟩
      change p ≠ _ at hne
      simpa [arcs,eval,hne,show p ∈ l from hp,parent] using fun i => (hh i).2

theorem realize {l : List Job} (ho : Ordered l) (hr : 1 ≤ r) (hs : 0 < s) (cap : need r l s ≤ N) :
    ∃ f : Fin s → Node → V,
    (∀ j ∈ l, ∀ e ∈ arcs j, ∀ i, G.Adj (f i e.1) (f i e.2)) ∧
    ∀ x : Node, x.1 ∈ l → ∀ y : Node, y.1 ∈ l → ∀ i k,
      f i x = f k y ↔ x = y ∧ (i = k ∨ x.2 = .leaf) := by
  obtain ⟨P⟩ := execute A ho hr hs cap
  refine ⟨eval P.f,fun j hj x hx => (P.adj hj x hx).2.2,?_⟩
  rintro ⟨j,a⟩ hj ⟨m,b⟩ hm i k
  constructor
  · intro h; obtain ⟨rfl,he⟩ := P.sep hj hm h
    cases a <;> cases b <;> simp_all [atom]
  · rintro ⟨h,rfl|hr⟩ <;> cases h
    · rfl
    · cases hr; rfl

end
end PP.PH
