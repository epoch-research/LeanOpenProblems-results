import Submission.Proof66.Work66.ProfileEq

/-! # Finite signatures for all ordinary target integers

For each later tag there is at most one earlier tag compatible with the
residue of the target. After pinning that tag and the two incoming bits,
the integer root-record table has at most two entries. A profile simply
stores the two bounded records, padded by `none`, and a regularity bit.
- -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout.ProfileCode
open E66.Slot

abbrev Fields (l : Slot) := Fin l.C × Fin l.C × Fin 2 × Fin 2
abbrev Piece (l : Slot) (B : ℕ) :=
  (Fin l.S × Fin l.S) × ((Fin B × Fin 2 × Fin 2) → Bool × (Fin 2 → Option (Fields l)))
abbrev S (L : Layout) (i j Nmax : ℕ) :=
  (Fin (Nmax/L.M i + 1) × Fin (L.D j)) ×
    ((s : ↥(L.active i ∩ L.active j)) → Piece (L.slot s) (L.J j))

private theorem small_rec {l : Slot} {u v z : ℕ} (e f : Fin 2)
    {r : Rec} (hr : r ∈ l.recordSet u v e f z) :
    r.1 < l.C ∧ r.2.1 < l.C ∧ r.2.2.1 < 2 ∧ r.2.2.2 < 2 := by
  obtain ⟨⟨x,y⟩,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hx,hy,-,-⟩ := l.mem_roots.mp hq
  have ax := l.hval u x
  have ay := l.hval v y
  have hp := Nat.zero_lt_one.trans l.hp
  exact ⟨l.hcol _ _,l.hcol _ _, (Nat.div_lt_iff_lt_mul hp).mpr (by have := e.isLt; dsimp; omega),
    (Nat.div_lt_iff_lt_mul hp).mpr (by have := f.isLt; dsimp; omega)⟩

private def narrow (l : Slot) (r : Rec) : Fields l :=
  (⟨r.1%l.C, Nat.mod_lt _ l.hC⟩, ⟨r.2.1%l.C,Nat.mod_lt _ l.hC⟩,
    ⟨r.2.2.1%2,Nat.mod_lt _ (by decide)⟩, ⟨r.2.2.2%2,Nat.mod_lt _ (by decide)⟩)

private def widen (l : Slot) (t : Fields l) : Rec := (t.1,t.2.1,t.2.2.1,t.2.2.2)

private theorem widen_narrow {l : Slot} {u v z : ℕ} {e f : Fin 2} {r : Rec}
    (hr : r ∈ l.recordSet u v e f z) : widen l (narrow l r) = r := by
  obtain ⟨ha,hb,hx,hy⟩ := small_rec e f hr
  simp only [widen,narrow,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

/-- Enumerate at most the first two elements of an arbitrary finite row. The
specific choice of a canonical finite-set enumeration is immaterial. -/
private def pick2 {α : Type*} (W : Finset α) (k : Fin 2) : Option α :=
  if h : k.val < W.card then some (W.equivFin.symm ⟨k,h⟩).val else none

private theorem mem_pick2 {α : Type*} {W : Finset α} (h : W.card ≤ 2) (x : α) :
    x ∈ W ↔ ∃ k : Fin 2, pick2 W k = some x := by
  constructor
  · intro hx
    let u : W := ⟨x,hx⟩
    let a := W.equivFin u
    refine ⟨⟨a, a.isLt.trans_le h⟩,?_⟩
    simp only [pick2, dif_pos a.isLt]
    change some (W.equivFin.symm (W.equivFin u)).val = some u.val
    rw [Equiv.symm_apply_apply]
  · rintro ⟨k,hk⟩
    unfold pick2 at hk
    split at hk
    next hlt =>
      exact Option.some.inj hk ▸ (W.equivFin.symm ⟨k,hlt⟩).property
    next => contradiction

private def row (l : Slot) (u v z : ℕ) (e f : Fin 2) : Bool × (Fin 2 → Option (Fields l)) := by
  classical exact (decide (l.regular u v (shift l.p e (l.x z)) (shift l.p f (l.y z))),
    pick2 ((l.recordSet u v e f z).image (narrow l)))

private theorem row_sound {l : Slot} {u v z z' : ℕ} (e f : Fin 2)
    (hcap : ∀ sx sy, (l.roots u v sx sy).card ≤ 2) (heq : row l u v z e f = row l u v z' e f) :
    l.recordSet u v e f z = l.recordSet u v e f z' ∧
    (l.regular u v (shift l.p e (l.x z)) (shift l.p f (l.y z)) ↔
      l.regular u v (shift l.p e (l.x z')) (shift l.p f (l.y z'))) := by
  classical
  have h (t : ℕ) : ((l.recordSet u v e f t).image (narrow l)).card ≤ 2 :=
    card_image_le.trans (l.card_recordSet_le hcap)
  have en : (l.recordSet u v e f z).image (narrow l) = (l.recordSet u v e f z').image (narrow l) := by
    ext x
    rw [mem_pick2 (h z), mem_pick2 (h z')]
    exact exists_congr fun k => by rw [show pick2 _ k = pick2 _ k from congrFun (congrArg Prod.snd heq) k]
  have id (t : ℕ) : (((l.recordSet u v e f t).image (narrow l)).image (widen l)) = l.recordSet u v e f t := by
    rw [image_image]
    convert_to (l.recordSet u v e f t).image id = _
    · apply image_congr; intro r hr; exact widen_narrow hr
    · rw [image_id]
  refine ⟨(id z).symm.trans ((congrArg (image (widen l)) en).trans (id z')), ?_⟩
  exact decide_eq_decide.mp (congrArg Prod.fst heq)

private def partner (A r v : ℕ) := if h : ∃ u < A, (u+v)%A = r then Nat.find h else 0

private theorem partner_eq {A r v u : ℕ} (hu : u<A) (hs : (u+v)%A=r) : partner A r v = u := by
  have hex : ∃ u<A,(u+v)%A=r := ⟨u,hu,hs⟩
  have ⟨hlt,heq⟩ := Nat.find_spec hex
  rw [partner, dif_pos hex]
  apply Nat.ModEq.eq_of_lt_of_lt _ hlt hu
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) (heq.trans hs.symm)

/-- Target signature. Its data live in the small finite product `S`. -/
def code (L : Layout) (i j Nmax n : ℕ) (hn : n ≤ Nmax) : S L i j Nmax :=
  ((⟨n/L.M i, Nat.lt_succ_of_le (Nat.div_le_div_right hn)⟩,
    ⟨n%L.D j, Nat.mod_lt _ (L.M_pos _)⟩), fun s =>
    let l := L.slot s
    let z := L.dig s n
    ((⟨l.gx z, Nat.mod_lt _ (Nat.zero_lt_one.trans l.hS)⟩,
      ⟨l.gy z, Nat.mod_lt _ (Nat.zero_lt_one.trans l.hS)⟩), fun k =>
      row l (partner (L.J i) (n%L.J i) k.1) k.1 z k.2.1 k.2.2))

private theorem piece_card (l : Slot) (B : ℕ) : Fintype.card (Piece l B) =
    l.S^2 * (2*(1+4*l.C^2)^2)^(4*B) := by
  simp only [Piece, Fields, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool]
  congr 1
  · ring
  · congr 1 <;> ring

theorem card (L : Layout) (i j Nmax : ℕ) : Fintype.card (S L i j Nmax) =
    (Nmax/L.M i + 1) * L.D j * ∏ s ∈ L.active i ∩ L.active j,
      (L.slot s).S^2 * (2*(1+4*(L.slot s).C^2)^2)^(4*L.J j) := by
  unfold S
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_pi]
  simp only [piece_card]
  apply congrArg ((Nmax/L.M i + 1) * L.D j * ·)
  exact (prod_subtype (L.active i ∩ L.active j) (fun _ => Iff.rfl)
    (fun s => (L.slot s).S^2 * (2*(1+4*(L.slot s).C^2)^2)^(4*L.J j))).symm


/-- Two equal codes determine the exact guards, integer record tables, and
regularity bits required by the same-profile transfer. Divisibility between
the two tag alphabets is not needed for this implication. -/
theorem code_eq_imp_sameProf {L : Layout} {i j Nmax n n' : ℕ}
    (hn : n ≤ Nmax) (hn' : n' ≤ Nmax) (Jpin : L.J i ∣ L.D j)
    (hcap : ∀ s ∈ L.active i ∩ L.active j, ∀ u<L.J i, ∀ v<L.J j, ∀ sx sy,
      ((L.slot s).roots u v sx sy).card ≤ 2)
    (eq : code L i j Nmax n hn = code L i j Nmax n' hn') : L.SameProf i j n n' := by
  have hi := congrArg (fun k : S L i j Nmax => k.1.1.val) eq
  have lo := congrArg (fun k : S L i j Nmax => k.1.2.val) eq
  change n % L.D j = n' % L.D j at lo
  have nr : n % L.J i = n' % L.J i := Nat.ModEq.of_dvd Jpin lo
  refine ⟨hi,lo,?_,?_⟩
  · intro s hs
    exact ⟨congrArg (fun k : S L i j Nmax => (k.2 ⟨s,hs⟩).1.1.val) eq,
      congrArg (fun k : S L i j Nmax => (k.2 ⟨s,hs⟩).1.2.val) eq⟩
  · intro s hs u hu v hv htag e he f hf
    let E : Fin 2 := ⟨e,by omega⟩
    let F : Fin 2 := ⟨f,by omega⟩
    have en := congrArg (fun k : S L i j Nmax => (k.2 ⟨s,hs⟩).2 (⟨v,hv⟩,E,F)) eq
    change row (L.slot s) (partner (L.J i) (n % L.J i) v) v (L.dig s n) E F =
      row (L.slot s) (partner (L.J i) (n' % L.J i) v) v (L.dig s n') E F at en
    rw [partner_eq hu htag, partner_eq hu (htag.trans nr)] at en
    exact row_sound E F (hcap s hs _ hu _ hv) en

end E66.Layout.ProfileCode
