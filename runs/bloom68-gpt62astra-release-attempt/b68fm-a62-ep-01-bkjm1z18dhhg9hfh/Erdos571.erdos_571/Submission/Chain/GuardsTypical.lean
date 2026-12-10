import Submission.Chain.LongMenu
import Submission.Chain.WedgeFinite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The dense-subset typical-pin lemma. Colors are finite subsets of labels;
counting them simultaneously separates *each tail's own* forbidden set. -/
namespace SC.Guards
open Finset Filter TreeCount
open scoped Classical
noncomputable section

private theorem average {α β : Type*} (E : Finset α) (X : Finset β) (p : α → β → Prop) [∀ a b, Decidable (p a b)] {c : ℕ}
    (hX : X.Nonempty) (many : ∀ e∈E, X.card ≤ c*(X.filter (p e)).card) :
    ∃ v∈X, E.card ≤ c*(E.filter (p · v)).card := by
  classical
  obtain ⟨v,hv,hm⟩ := Wedge.sum_max X hX (fun v ↦ (E.filter (p · v)).card)
  have h := sum_le_sum many
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at h
  have ht : (∑ e∈E, (X.filter (p e)).card) = ∑ v∈X, (E.filter (p · v)).card := by
    simp only [card_filter]; rw [sum_comm]
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right (c:=X.card) ?_ (card_pos.mpr hX)⟩
  calc _ ≤ _ := h
       _ ≤ c * (X.card * (E.filter (p · v)).card) := Nat.mul_le_mul_left c (ht.le.trans hm)
       _ = _ := by rw [mul_comm X.card,mul_assoc]

/-- Simultaneously keep both ends of many items while deleting their respective
forbidden sets. Only the number of constrained bits per item enters the loss. -/
theorem half_color {α : Type} (E : Finset α) (keep ban : α → Finset ℕ) {c : ℕ}
    (sep : ∀ e∈E, Disjoint (keep e) (ban e))
    (cost : ∀ e∈E, (keep e ∪ ban e).card ≤ c) : ∃ V : Finset ℕ,
    E.card ≤ 2^c * (E.filter fun e ↦ keep e ⊆ V ∧ Disjoint (ban e) V).card := by
  classical
  let X := E.biUnion fun e ↦ keep e ∪ ban e
  let ok (e : α) (V : Finset ℕ) := keep e ⊆ V ∧ Disjoint (ban e) V
  have many (e) (he : e∈E) : X.powerset.card ≤ 2^c * (X.powerset.filter (ok e)).card := by
    let A := keep e ∪ ban e
    have sub : A ⊆ X := subset_biUnion_of_mem (fun a ↦ keep a ∪ ban a) he
    have add : (X \ A).card + A.card = X.card := card_sdiff_add_card_eq_card sub
    have inj : (X \ A).powerset.card ≤ (X.powerset.filter (ok e)).card := by
      apply card_le_card_of_injOn (fun s ↦ s ∪ keep e)
      · intro s hs
        have h := mem_powerset.mp hs
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) (subset_union_left.trans sub)),subset_union_right,?_⟩
        rw [Finset.disjoint_union_right]; refine ⟨disjoint_left.mpr ?_,(sep e he).symm⟩
        exact fun x hx hx' ↦ (mem_sdiff.mp (h hx')).2 (mem_union_right _ hx)
      · intro s hs t ht eq
        ext x
        by_cases hx : x∈keep e
        · have no (u) (hu : u ∈ (X \ A).powerset) : x ∉ u := fun h ↦
            (mem_sdiff.mp (mem_powerset.mp hu h)).2 (mem_union_left _ hx)
          simp [no _ hs,no _ ht]
        · simpa [hx] using (show x∈s∪keep e ↔ x∈t∪keep e from by rw [show s ∪ keep e=t ∪ keep e from eq])
    rw [card_powerset,← add,pow_add,mul_comm]; apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (cost e he))
    simpa using inj
  obtain ⟨V,_,hV⟩ := average E X.powerset ok ⟨∅,mem_powerset.mpr (empty_subset _)⟩ many
  exact ⟨V,hV⟩

/-- A guide pack in the original host with the designated sockets in `S`.
Every row, including its shared roots, misses `U`. -/
def GuideAt (P : Form) (H : Host) (o : Bool) (R pin sock p : ℕ) (S U : Finset ℕ) : Prop :=
  ∃ f : Fin R → Lab, Packing P H o R f ∧ ∀ i, f i pin=p ∧ f i sock∈S ∧ ∀ x∈P.verts, f i x∉U

def Typical (P : Form) (H : Host) (o : Bool) (d L R w pin sock p : ℕ) : Prop :=
  ∀ S ⊆ H.nb p, d ≤ L*S.card → ∀ U : Finset ℕ, U.card ≤ w → p ∉ U → GuideAt P H o R pin sock p S U

def badPins (P : Form) (H : Host) (o : Bool) (d L R w pin sock : ℕ) := H.verts.filter fun p ↦
  H.side p = xor (P.side pin) o ∧ ¬ Typical P H o d L R w pin sock p

/-- Connected forms with an actual edge have no isolated roles. -/
theorem incident_of_conn {P : Form} (conn : P.Conn) {p s} (hp : p∈P.verts) (hs : s∈P.verts) (hne : p≠s)
    {x} (hx : x∈P.verts) : ∃ y, P.Join x y := by
  have hsub : {x} ⊂ P.verts := Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,by
    intro e; rw [← e,mem_singleton] at hp hs; exact hne (hp.trans hs.symm)⟩
  obtain ⟨z,hz,y,_,hy⟩ := conn {x} hsub (singleton_nonempty _)
  simpa only [mem_singleton.mp hz] using (show ∃ y, P.Join z y from ⟨y,hy⟩)

private theorem bad_subhost {P : Form} {H : Host} {o : Bool} {d L R w pin sock : ℕ}
    (hR : 0<R) (hpin : pin ∈ P.roots) (hpv : pin ∈ P.verts) (edge : P.Join pin sock)
    (inc : ∀ x∈P.verts, ∃ y, P.Join x y) : ∃ J : Host, J.Sub H ∧
    (2*L*w ≤ d → (badPins P H o d L R w pin sock).card*d ≤ 2*L*2^(w+2)*J.edges.card) ∧
    ¬ Occurs P J o R := by
  classical
  let B := badPins P H o d L R w pin sock
  have bad (p) : ∃ S U : Finset ℕ, p∈B → S⊆H.nb p ∧ d≤L*S.card ∧ U.card≤w ∧ p∉U ∧ ¬GuideAt P H o R pin sock p S U := by
    by_cases h : p∈B
    · have h' := (mem_filter.mp h).2.2
      unfold Typical at h'; push Not at h'; obtain ⟨S,hs,hd,U,hu,hn,hh⟩ := h'
      exact ⟨S,U,fun _ ↦ ⟨hs,hd,hu,hn,hh⟩⟩
    · exact ⟨∅,∅,by tauto⟩
  choose S U hSU using bad
  let nb (p) := S p \ U p
  let per (p : ℕ) := (nb p).image fun x ↦ (p,x)
  let E := B.biUnion per
  have spec {e : ℕ×ℕ} : e∈E ↔ e.1∈B ∧ e.2∈nb e.1 := by
    rcases e with ⟨p,x⟩; simp [E,per]
  let col := xor (P.side pin) o
  have hstored {p x} (he : (p,x)∈E) : Long.directed col p x ∈ H.edges := by
    obtain ⟨hp,hx⟩ := spec.mp he
    exact Long.stored (mem_filter.mp ((hSU p hp).1 (mem_sdiff.mp hx).1)).2 (mem_filter.mp hp).2.1
  obtain ⟨V,hV⟩ := half_color E (fun e ↦ {e.1,e.2}) (fun e ↦ U e.1) (c:=w+2) (by
    intro e he; obtain ⟨hp,hx⟩ := spec.mp he; simp [(hSU _ hp).2.2.2.1,(mem_sdiff.mp hx).2]) (by
    intro e he; have hu := (hSU _ (spec.mp he).1).2.2.1
    exact (card_union_le ..).trans (by have := card_insert_le e.1 {e.2}; simp at this; omega))
  let A := E.filter fun e ↦ ({e.1,e.2} : Finset ℕ) ⊆ V ∧ Disjoint (U e.1) V
  let store (e : ℕ×ℕ) := Long.directed col e.1 e.2
  obtain ⟨J,hJ,eJ⟩ := Long.restrictEdges H (A.image store) (by
    rintro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz; exact hstored (mem_filter.mp he).1)
  have hinj : Function.Injective store := fun _ _ h ↦ Prod.ext (Long.directed_inj h).1 (Long.directed_inj h).2
  have hcard : J.edges.card = A.card := by rw [eJ,card_image_of_injective _ hinj]
  refine ⟨J,hJ,?_,?_⟩
  · intro hd
    have deg (p) (hp : p∈B) : d ≤ 2*L*(per p).card := by
      have c := card_le_card (show S p ⊆ nb p ∪ U p by simp [nb])
      have c' := c.trans (card_union_le ..)
      have h := (hSU p hp).2.1.trans (Nat.mul_le_mul_left _ (c'.trans (Nat.add_le_add_left (hSU p hp).2.2.1 _)))
      dsimp only [per]; rw [card_image_of_injective _ (Prod.mk_right_injective p)]; nlinarith only [h,hd]
    have dis : (↑B : Set ℕ).PairwiseDisjoint per := by
      intro p _ q _ h; apply disjoint_left.mpr; rintro z hp hq
      obtain ⟨x,_,rfl⟩ := mem_image.mp hp; obtain ⟨y,_,e⟩ := mem_image.mp hq; exact h (congrArg Prod.fst e.symm)
    have mass := sum_le_sum deg
    simp only [sum_const,nsmul_eq_mul,← mul_sum,← card_biUnion dis] at mass
    rw [hcard]; exact mass.trans (by simpa only [mul_assoc,A,E] using Nat.mul_le_mul_left (2*L) hV)
  · rintro ⟨f,hf⟩
    have inV {x y} (h : J.Adj x y) : x∈V := by
      rcases h with h|h <;> rw [eJ] at h <;> obtain ⟨e,he,eq⟩ := mem_image.mp h <;>
        have both := (mem_filter.mp he).2.1 <;> rcases e with ⟨p,z⟩ <;>
        simp only [insert_subset_iff,singleton_subset_iff] at both <;>
        dsimp only [store,Long.directed] at eq <;> split at eq <;> obtain ⟨_,_⟩ := Prod.mk.inj eq <;> simp_all
    let p := f ⟨0,hR⟩ pin
    have ep (i) : f i pin = p := by
      by_cases hi : i=⟨0,hR⟩
      · rw [hi]
      · exact (hf.2 i _ hi).1 pin hpin
    have arc (i) : (p,f i sock)∈A := by
      have h := Long.stored (fits_join (hf.1 i) edge) ((hf.1 i).2.1 pin hpv).2
      rw [ep i,eJ] at h; obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact hinj (show store e=store (p,f i sock) from eq) ▸ he
    have h₀ := mem_filter.mp (arc ⟨0,hR⟩)
    have bh := hSU p (spec.mp h₀.1).1
    apply bh.2.2.2.2; refine ⟨f,⟨fun i ↦ Long.fits_sub hJ (hf.1 i),hf.2⟩,?_⟩
    intro i; refine ⟨ep i,(mem_sdiff.mp (spec.mp (mem_filter.mp (arc i)).1).2).1,?_⟩
    intro x hx hbad; obtain ⟨y,hy⟩ := inc x hx
    exact disjoint_left.mp h₀.2.2 hbad (inV (fits_join (hf.1 i) hy))

/-- In the given sequence, the number of bad pins on the prescribed side is
`o(n)` for *each predetermined* density, arity and avoidance budget. The
forcing assumption is used on a new dense, side-preserving edge refinement. -/
theorem typical_pin {W : World} {G : Seq} {P : Form} {o : Bool} {pin sock : ℕ}
    (force : W.Force G P o) (hpin : pin∈P.roots) (hpv : pin∈P.verts) (edge : P.Join pin sock)
    (inc : ∀ x∈P.verts, ∃ y, P.Join x y) (L R w C : ℕ) : ∀ᶠ i in W.u.toFilter,
    C*(badPins P (G i) o (W.d i) L R w pin sock).card < W.n i := by
  by_cases hR : R=0
  · subst R; filter_upwards [W.npos] with i hi
    have empty : badPins P (G i) o (W.d i) L 0 w pin sock = ∅ := by
      apply filter_eq_empty_iff.mpr; intro p _ h; apply h.2
      exact fun _ _ _ _ _ _ ↦ ⟨Fin.elim0,⟨fun i ↦ i.elim0,fun i ↦ i.elim0⟩,fun i ↦ i.elim0⟩
    simp [empty,hi]
  by_contra neg
  have many := W.u.eventually_not.mpr neg
  choose J sub den no using fun i ↦ bad_subhost (H:=G i) (d:=W.d i) (L:=L) (w:=w) (Nat.pos_of_ne_zero hR) hpin hpv edge inc (o:=o)
  have ref : W.Ref J G := by
    refine ⟨⟨C*(2*L*2^(w+2)),?_⟩,Eventually.of_forall sub⟩
    filter_upwards [many,W.d_top.eventually_ge_atTop (2*L*w)] with i hm hd
    exact (Nat.mul_le_mul_right (W.d i) (Nat.le_of_not_gt hm)).trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left C (den i hd))
  exact (force J ref R).exists.elim fun i hi ↦ no i hi

end
end SC.Guards
