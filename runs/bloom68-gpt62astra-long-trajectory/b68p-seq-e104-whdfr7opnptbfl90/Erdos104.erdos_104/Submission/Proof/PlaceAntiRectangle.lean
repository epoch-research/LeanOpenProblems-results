import Submission.Proof.PlaceAntiEntry

/-! # Dense physical rectangles pay for one pair of opposite references
The box norm calculation is on occupied edges. Four-cycle homomorphisms are
sufficient: the marked rectangle inequality works also on a repeated side.
Such degeneracies can alternatively be subtracted at cost at most `2 n³`. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset Research104.PlaceShort
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {α : Type*} [DecidableEq α]

abbrev Rect (α : Type*) := (α × α) × (α × α)
def corners (r : Rect α) : Finset (α×α) := {(r.1.1,r.2.1),(r.1.1,r.2.2),(r.1.2,r.2.1),(r.1.2,r.2.2)}
def grid (P : Finset α) (E : Finset (α×α)) := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun r => corners r ⊆ E)

theorem grid_density (P : Finset α) (E : Finset (α×α)) (sub : E⊆P ×ˢ P) : E.card^4 ≤ P.card^4*(grid P E).card := by
  let N b := P.filter fun a => (a,b)∈E
  let M (r : α×α) := P.filter fun b => (r.1,b)∈E ∧ (r.2,b)∈E
  have edge : E.card=∑ b∈P,(N b).card := by
    have eq : E=(P ×ˢ P).filter (fun e => e∈E) := by ext p; simp only [mem_filter,and_iff_right_of_imp (fun h : p∈E => sub h)]
    conv_lhs => rw [eq]
    change _=∑ b∈P,(P.bipartiteBelow (fun a b => (a,b)∈E) b).card
    rw [←sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P) (t:=P) (fun a b => (a,b)∈E)]
    simp only [card_eq_sum_ones,sum_filter,sum_product,bipartiteAbove]
  have wedge : ∑ b∈P,(N b).card^2=∑ r∈P ×ˢ P,(M r).card := by
    let R b (r : α×α) := (r.1,b)∈E ∧ (r.2,b)∈E
    have eq b : (P ×ˢ P).bipartiteAbove R b=N b ×ˢ N b := by ext; simp [bipartiteAbove,N,R]; tauto
    simpa only [eq,card_product,pow_two,M,R,bipartiteBelow] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P) (t:=P ×ˢ P) R
  have rect : (grid P E).card=∑ r∈P ×ˢ P,(M r).card^2 := by
    let R (r s : α×α) := corners (r,s)⊆E
    have eq r : (P ×ˢ P).bipartiteAbove R r=M r ×ˢ M r := by ext; simp [bipartiteAbove,R,M,corners,insert_subset_iff]; tauto
    have bill : (grid P E).card=∑ r∈P ×ˢ P,((P ×ˢ P).bipartiteAbove R r).card := by simp only [grid,R,bipartiteAbove,card_eq_sum_ones,sum_filter,sum_product]
    simpa only [eq,card_product,pow_two] using bill
  have w : E.card^2 ≤ P.card*(∑ r∈P ×ˢ P,(M r).card) := by rw [edge,←wedge]; exact sq_sum_le_card_mul_sum_sq
  have z : (∑ r∈P ×ˢ P,(M r).card)^2 ≤ (P.card^2)*(grid P E).card := by rw [rect,pow_two P.card,←card_product]; exact sq_sum_le_card_mul_sum_sq
  calc E.card^4=(E.card^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left w 2
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ z
    _ = _ := by ring

/-- Removing repeated rows and columns costs only `2 n³`. Thus the box norm
lower bound also gives genuinely nondegenerate four-cycles at positive density. -/
theorem proper_cycles (P : Finset α) (E : Finset (α×α)) (sub : E⊆P ×ˢ P) :
    E.card^4 ≤ P.card^4*(((grid P E).filter (fun r => r.1.1≠r.1.2 ∧ r.2.1≠r.2.2)).card+2*P.card^3) := by
  let G := grid P E; let p (r : Rect α) := r.1.1≠r.1.2 ∧ r.2.1≠r.2.2
  let F := P ×ˢ (P ×ˢ P); let a (u : α×(α×α)) : Rect α := ((u.1,u.1),u.2); let b (u : α×(α×α)) : Rect α := (u.2,(u.1,u.1))
  have small : G.filter (fun r => ¬p r)⊆F.image a ∪ F.image b := by
    rintro ⟨⟨x,X⟩,y,Y⟩ he; obtain ⟨hr,n⟩ := mem_filter.mp he; have q := (mem_filter.mp hr).1
    obtain ⟨⟨hx,hX⟩,hy,hY⟩ := (show (x∈P ∧ X∈P) ∧ y∈P ∧ Y∈P by simpa using q)
    by_cases e : x=X
    · subst X; exact mem_union_left _ (mem_image.mpr ⟨(x,y,Y),by simpa [F] using And.intro hx (And.intro hy hY),rfl⟩)
    · have e' : y=Y := by by_contra nn; exact n ⟨e,nn⟩
      subst Y; exact mem_union_right _ (mem_image.mpr ⟨(y,x,X),by simpa [F] using And.intro hy (And.intro hx hX),rfl⟩)
  have sc := (card_le_card small).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  have fc : F.card=P.card^3 := by simp [F]; ring
  have eq := card_filter_add_card_filter_not (s:=G) p
  exact (grid_density P E sub).trans (Nat.mul_le_mul_left _ (show G.card≤(G.filter p).card+2*P.card^3 by rw [fc] at sc; omega))

/-- Rectangles formed by permuting each of two endpoints in each side. -/
def flips (r : Rect α) : Finset (Rect α) := {r,(r.1.swap,r.2),(r.1,r.2.swap),(r.1.swap,r.2.swap)}
theorem flips_four (r : Rect α) : (flips r).card≤4 := by
  unfold flips; exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) 1).trans ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) 1) 1).trans (by simp)))

/-- The four rows/columns are actual occupied corners. At least one
orientation tests the chosen corner against the two opposite vertices. -/
theorem grid_bill (P : Finset α) (E : Finset (α×α)) (test : α×α → α×α → Prop) (depth : α×α → ℤ)
    (ep : E⊆P ×ˢ P) (ok : ∀ r∈grid P E, (∀ c∈corners r,depth (r.1.1,r.2.1)≤depth c) → test (r.1.2,r.2.2) (r.1.1,r.2.1))
    {t : ℕ} (cap : ∀ p∈E,(E.filter (test p)).card≤t) : (grid P E).card ≤ 4*P.card^2*t := by
  let make (p e : α×α) : Rect α := ((e.1,p.1),(e.2,p.2))
  let G := E.biUnion (fun p => (E.filter (test p)).biUnion (fun e => flips (make p e)))
  have sub : grid P E ⊆ G := by
    rintro ⟨⟨a,A⟩,b,B⟩ hr
    let r : Rect α := ((a,A),(b,B))
    have ⟨pp,sub⟩ := mem_filter.mp hr; obtain ⟨⟨ha,hA⟩,hb,hB⟩ := (show (a∈P ∧ A∈P) ∧ b∈P ∧ B∈P by simpa using pp)
    obtain ⟨c,hc,mn⟩ := exists_min_image (corners r) depth (insert_nonempty ..)
    have use (s : Rect α) (ec : corners s=corners r) (mem : s∈(P ×ˢ P) ×ˢ (P ×ˢ P)) (eq : c=(s.1.1,s.2.1)) (fl : r∈flips s) : r∈G := by
      have atE := ec ▸ sub; have eh : (s.1.1,s.2.1)∈corners s := by simp [corners]
      have ref : (s.1.2,s.2.2)∈E := atE (by simp [corners])
      have hit := ok s (mem_filter.mpr ⟨mem,atE⟩) (fun g hg => eq ▸ mn g (ec ▸ hg))
      exact mem_biUnion.mpr ⟨_,ref,mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨atE eh,hit⟩,fl⟩⟩
    change r∈G; simp only [corners,r,mem_insert,mem_singleton] at hc
    rcases hc with h|h|h|h
    · exact use ((a,A),(b,B)) rfl pp h (by simp [r,flips])
    · exact use ((a,A),(B,b)) (by ext; simp [corners,r]; tauto) (by simp_all) h (by simp [flips,r])
    · exact use ((A,a),(b,B)) (by ext; simp [corners,r]; tauto) (by simp_all) h (by simp [flips,r])
    · exact use ((A,a),(B,b)) (by ext; simp [corners,r]; tauto) (by simp_all) h (by simp [flips,r])
  apply (card_le_card sub).trans; apply card_biUnion_le.trans
  calc _ ≤ ∑ _ ∈ E,t*4 := sum_le_sum fun p hp => card_biUnion_le.trans ((sum_le_card_nsmul _ _ 4 (fun _ _ => flips_four _)).trans (Nat.mul_le_mul_right _ (cap p hp)))
       _ = 4*E.card*t := by simp; ring
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simpa only [card_product,←sq] using card_le_card ep))

variable {K : Type*} [Field K] {T : Table} {B : Raw K T} {C : Clock K}
def Ref (C : Clock K) (B : Raw K T) (p : ℂ × ℂ) (h : ℂ) :=
  let D := G C; let d := B.depth C h
  D.Deep d (B.pole h 0-B.s p.1) ∨ D.Deep d (B.pole h 1-B.s p.2) ∨
    (D.At d (B.pole h 0-B.s p.1) ∧ D.At d (B.pole h 1-B.s p.2))

/-- Physical pair-codegree two is allowed. The cost in the fourth power is
`2^4 * 4`; no 4-cycle density or common-reference hypothesis. -/
theorem reference_bill [CharZero C.k] (P : Packet C B) (nz : ∀ h∈T.sites,B.defect h≠0) {t : ℕ}
    (cap : ∀ p∈T.sites.image (fun h => (T.w h 0,T.w h 1)),(T.sites.filter (Ref C B p)).card≤t) : T.sites.card^4≤64*T.pins.card^6*t := by
  let v (h : ℂ) := (T.w h 0,T.w h 1); let E := T.sites.image v; let pin := T.pins
  have sub : E⊆pin ×ˢ pin := by intro p hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hp; exact mem_product.mpr ⟨T.pin_mem _ hh _,T.pin_mem _ hh _⟩
  let get (p : ℂ × ℂ) := if h : p∈E then (mem_image.mp h).choose else 0
  have spec {p} (hp:p∈E) : get p∈T.sites ∧ v (get p)=p := by dsimp only [get]; rw [dif_pos hp]; exact (mem_image.mp hp).choose_spec
  have inj : Set.InjOn get E := fun p hp q hq e => (spec hp).2.symm.trans ((congrArg v e).trans (spec hq).2)
  have mult : T.sites.card≤E.card*2 := by
    rw [card_eq_sum_card_fiberwise (show Set.MapsTo v T.sites E from fun h hh => mem_image_of_mem v hh)]
    exact sum_le_card_nsmul E _ _ (fun p _ => by simpa [v,Prod.ext_iff] using pair_cap T Subset.rfl (by decide : (0:Fin 3)≠1) p.1 p.2)
  let test p q := Ref C B p (get q); let d p := B.depth C (get p)
  have pay p (hp:p∈E) : (E.filter (test p)).card≤t := (card_le_card_of_injOn get (fun _ hh => mem_filter.mpr ⟨(spec (mem_filter.mp hh).1).1,(mem_filter.mp hh).2⟩) (inj.mono (filter_subset ..))).trans (cap p hp)
  let l (p : ℂ) : Low K := ⟨B.s p,(B.pin p).2⟩
  let corner (p : ℂ × ℂ) (hp:p∈E) : Corner (l p.1) (l p.2) := ⟨B.z (get p),B.w (get p),congrArg Prod.fst (spec hp).2 ▸ B.bar _ (spec hp).1 0,congrArg Prod.snd (spec hp).2 ▸ B.bar _ (spec hp).1 1⟩
  have un {p} (hp:p∈E) : (corner p hp).Units C.v := by
    have a := (P.mark _ (spec hp).1).left; have b := (P.mark _ (spec hp).1).right
    simpa only [Corner.Units,corner,l,Raw.sp,Raw.pole,show T.w (get p) 0=p.1 from congrArg Prod.fst (spec hp).2,show T.w (get p) 1=p.2 from congrArg Prod.snd (spec hp).2,Gauge.At,zpow_zero,G,clockGauge] using And.intro a b
  have val {p} (hp:p∈E) : C.v (corner p hp).defect=(G C).ρ^d p := by
    have e := clock_at C _ (nz _ (spec hp).1); change C.v (B.defect (get p))=_ at e
    simpa only [d,Raw.depth,Corner.defect,Raw.defect,Raw.pole,l,corner,show T.w (get p) 0=p.1 from congrArg Prod.fst (spec hp).2,show T.w (get p) 1=p.2 from congrArg Prod.snd (spec hp).2] using e
  have cb := grid_bill pin E test d sub (t:=t) (cap:=pay) (by
    rintro ⟨⟨a,A⟩,b,B'⟩ hr mn
    have cornersIn := (mem_filter.mp hr).2
    have h₀ : (a,b)∈corners ((a,A),(b,B')) := by simp [corners]
    have h₁ : (A,b)∈corners ((a,A),(b,B')) := by simp [corners]
    have h₂ : (a,B')∈corners ((a,A),(b,B')) := by simp [corners]
    have h₃ : (A,B')∈corners ((a,A),(b,B')) := by simp [corners]
    have e := cornersIn h₀; have f := cornersIn h₁; have g := cornersIn h₂; have h := cornersIn h₃
    have dom {p} (hp:p∈corners ((a,A),(b,B'))) : C.v (corner p (cornersIn hp)).defect≤C.v (corner (a,b) e).defect := by rw [val (cornersIn hp),val e]; exact (G C).anti.antitone (mn _ hp)
    have a0 {p} (hp:p∈E) : B.pole (get p) 0=B.s p.1 := congrArg B.s (congrArg Prod.fst (spec hp).2)
    have a1 {p} (hp:p∈E) : B.pole (get p) 1=B.s p.2 := congrArg B.s (congrArg Prod.snd (spec hp).2)
    have gap := (P.mark _ (spec e).1).sep (two_at C) (by decide : (1:Fin 3)≠0); rw [a0 e,a1 e] at gap
    have ca := P.pa _ (spec f).1 _ (spec e).1; have cb := P.pb _ (spec g).1 _ (spec e).1; rw [a0 f,a0 e] at ca; rw [a1 g,a1 e] at cb
    have result := marked_reference C.v (corner (a,b) e) (corner (A,b) f) (corner (a,B') g) (corner (A,B') h) (un e) (un f) (un g) (un h)
      (by simpa [Gauge.At,G,clockGauge] using two_at C) (by simpa [Gauge.At,G,clockGauge,l] using gap) (by simpa [Gauge.Deep,G,clockGauge,l] using ca) (by simpa [Gauge.Deep,G,clockGauge,l] using cb)
      (dom h₁) (dom h₂) (dom h₃) (C.v.ne_zero_iff.mp ((val e).trans_ne (zpow_ne_zero _ (G C).pos.ne')))
    rw [val e] at result; change Ref C B (A,B') (get (a,b)); simp only [Ref,a0 e,a1 e]; exact result)
  have ct := grid_density pin E sub
  calc T.sites.card^4 ≤ _ := Nat.pow_le_pow_left mult 4
    _ = E.card^4*16 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (ct.trans (Nat.mul_le_mul_left _ cb))
    _ = _ := by ring

/-- One pair of references for a dense set of *old marks*. Positive density
is measured against the whole physical pin budget, not just distinct residues. -/
theorem common_references [CharZero C.k] (P : Packet C B) (nz : ∀ h∈T.sites,B.defect h≠0) (ns:T.sites.Nonempty)
    {δ : ℝ} (dp : 0≤δ) (dense : δ*(size T)^2≤mass T) : ∃ p∈T.sites.image (fun h => (T.w h 0,T.w h 1)),
    δ^4/64*(size T)^2≤((T.sites.filter (Ref C B p)).card:ℝ) := by
  let F := T.sites.image (fun h => (T.w h 0,T.w h 1)); let t (p : ℂ × ℂ) := (T.sites.filter (Ref C B p)).card
  obtain ⟨p,hp,mx⟩ := exists_max_image F t (ns.image _)
  have rb : (mass T)^4≤64*(size T)^6*(t p:ℝ) := by exact_mod_cast reference_bill P nz mx
  have big := (pow_le_pow_left₀ (mul_nonneg dp (sq_nonneg _)) dense 4).trans rb
  obtain ⟨f,hf⟩ := ns
  have npos : 0<size T := Nat.cast_pos.mpr (card_pos.mpr ⟨_,T.pin_mem f hf 0⟩)
  have lo : δ^4*(size T)^2≤64*t p := le_of_mul_le_mul_right (a:=(size T)^6) (by nlinarith only [big]) (pow_pos npos 6)
  exact ⟨p,hp,by change _≤(t p:ℝ); linarith only [lo]⟩
end
end PlaceAnti
