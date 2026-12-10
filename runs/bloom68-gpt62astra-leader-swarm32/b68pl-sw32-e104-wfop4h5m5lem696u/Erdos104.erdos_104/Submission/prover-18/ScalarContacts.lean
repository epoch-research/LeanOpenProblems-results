import Submission.LayerGauges
import Submission.RawContacts

/-!
# Actual bounded-owner events as finite regular scalar contact records

A single projective change of scalar coordinate can be made before the jet argument. It avoids
the finitely many exceptional residues simultaneously for all sites and all active places.
- value of the changed coordinate is integral at every test;
- contact order at the distinct endpoints can only increase;
- height does not increase and no two labels are identified.
The scalar records below still count the original private events with their true multiplicities.
-/
noncomputable section
namespace Erdos104.GaugeLayer

open TauCeti TauCeti.AlgebraicGeometry Finset Erdos104.FunctionHeight
attribute [local instance] Classical.propDecidable Classical.decEq
variable {k F I : Type*} [Field k] [Field F] [Algebra k F]

/-- Simultaneous avoidance in the constant field. A finite list of sites at each of finitely
many places rules out at most one residue per pair, regardless of the residue extensions. -/
theorem avoid_residue [Finite I] [Infinite k] (f : I → F) (S : Finset (Place k F)) :
    ∃ c : k, (∀ i, f i ≠ algebraMap k F c) ∧
      ∀ v ∈ S, ∀ i, v.ord (f i-algebraMap k F c) ≤ 0 := by
  let C (i : I) := {c : k | f i = algebraMap k F c}
  let B (v : Place k F) (i : I) := {c : k | 0 < v.ord (f i-algebraMap k F c)}
  have hC (i : I) : (C i).Subsingleton := by
    intro c hc d hd
    exact (algebraMap k F).injective (hc.symm.trans hd)
  have hB (v : Place k F) (i : I) : (B v i).Subsingleton := by
    intro c hc d hd; by_contra hn
    have hval : (f i-algebraMap k F c) - (f i-algebraMap k F d) = algebraMap k F (d-c) := by
      rw [map_sub]; abel
    have hneq : (f i-algebraMap k F c) - (f i-algebraMap k F d) ≠ 0 := by
      rw [hval, map_ne_zero]; exact sub_ne_zero.mpr (Ne.symm hn)
    have hh := (placeOrder v).tri hneq
    change min (v.ord (f i-algebraMap k F c)) (v.ord (f i-algebraMap k F d)) ≤
        v.ord ((f i-algebraMap k F c) - (f i-algebraMap k F d)) at hh
    rw [hval,v.ord_algebraMap] at hh
    exact (not_lt.mpr hh) (lt_min hc hd)
  have hfin : ((⋃ i, C i) ∪ ⋃ (v : S) (i : I), B v.val i).Finite :=
    (Set.finite_iUnion (fun i => (hC i).finite)).union
      (Set.finite_iUnion (fun v => Set.finite_iUnion (fun i => (hB v.val i).finite)))
  obtain ⟨c,hc⟩ := hfin.exists_notMem
  refine ⟨c, fun i hi => hc (Or.inl <| Set.mem_iUnion.mpr ⟨i,hi⟩), ?_⟩
  intro v hv i
  exact le_of_not_gt fun hi => hc (Or.inr <| Set.mem_iUnion.mpr ⟨⟨v,hv⟩,Set.mem_iUnion.mpr ⟨i,hi⟩⟩)

/-- Projective regularization with no increase in any of the site heights; all difference
orders are preserved or improved, and no regularity at the other places is requested. -/
theorem regular_coordinates [Finite I] [Infinite k] (hF : IsFunctionField k F) (S : Finset (Place k F))
    (f : I → F) (hf : Function.Injective f) :
    ∃ x : I → F, Function.Injective x ∧ (∀ i, height hF (x i) ≤ height hF (f i)) ∧
      (∀ v ∈ S, ∀ i, 0 ≤ v.ord (x i)) ∧ (∀ v ∈ S, ∀ i j,
        v.ord (f i-f j) ≤ v.ord (x i-x j)) := by
  obtain ⟨c,hc,hv⟩ := avoid_residue f S
  let t (i : I) := f i - algebraMap k F c
  have ht (i : I) : t i ≠ 0 := sub_ne_zero.mpr (hc i)
  have htinj : Function.Injective t := by
    intro i j h; apply hf; exact sub_left_inj.mp h
  refine ⟨fun i => (t i)⁻¹, inv_injective.comp htinj, ?_, ?_, ?_⟩
  · intro i; rw [height_inv]; exact (height_sub hF _ _).trans (by simp)
  · intro v hS i; rw [v.ord_inv]; exact neg_nonneg.mpr (hv v hS i)
  · intro v hS i j; by_cases hij : i = j
    · simp [hij]
    · have hx : t j-t i ≠ 0 := sub_ne_zero.mpr (htinj.ne (Ne.symm hij))
      rw [inv_sub_inv (ht i) (ht j),div_eq_mul_inv, v.ord_mul hx (inv_ne_zero <| mul_ne_zero (ht i) (ht j)),
        v.ord_inv,v.ord_mul (ht i) (ht j)]
      have ht' : t j-t i = -(f i-f j) := by dsimp [t]; abel
      rw [ht',v.ord_neg]; have hv₁ := hv v hS i; have hv₂ := hv v hS j
      dsimp [t]; omega

/-- A finite contact system on integral scalar coordinates. Bounds refer to records (not
merely distinct pairs), so genuine multiple events at a given depth are permitted. The
place set is fixed and the tested layer count involves only realized `(v,h)` pairs. -/
structure ScalarRecords (hF : IsFunctionField k F) (S : Finset (Place k F))
    (I C : Type*) [Fintype C] (H K P L : ℕ) where
  x : I → F
  inj : Function.Injective x
  site_height : ∀ i, height hF (x i) ≤ H
  regular : ∀ v : S, ∀ i, 0 ≤ v.val.ord (x i)
  v : C → S
  h : C → ℕ
  left : C → I
  right : C → I
  depth_pos : ∀ c, 0 < h c
  distinct : ∀ c, left c ≠ right c
  contact : ∀ c, 2*(h c:ℤ) ≤ (v c).val.ord (x (left c) - x (right c))
  incidence : ∀ v₀ h₀ i, (univ.filter (fun c => v c = v₀ ∧ h c = h₀ ∧ (left c = i ∨ right c = i))).card ≤ K
  pairs : ∀ i j, (univ.filter (fun c => left c = i ∧ right c = j)).card ≤ P
  layers : (univ.image fun c => (v c, h c)).card ≤ L

namespace ScalarRecords
variable {hF : IsFunctionField k F} {S : Finset (Place k F)} {J C : Type*} [Fintype I] [Fintype C] [Fintype J]
variable {H K P L B : ℕ} (T : ScalarRecords hF S I C H K P L)

/-- The actual zero-based TC input to the global scalar-contact argument. Renumbering the
records permits a uniform size-indexed output over sites of any universe. -/
def toRaw (e : J ≃ C) (hK : K ≤ B) (hP : P ≤ B*H) (hL : L ≤ B*Fintype.card I*H) :
    Erdos104.ScalarContact.Raw hF I J H B where
  marks := univ
  x := T.x
  injective := T.inj
  height_le := T.site_height
  l := T.left ∘ e
  r := T.right ∘ e
  place := fun j => (T.v (e j)).val
  level := fun j => T.h (e j)-1
  left_regular := fun j _ => T.regular _ _
  right_regular := fun j _ => T.regular _ _
  distinct := fun j _ => T.distinct (e j)
  contact := by
    intro j _
    have hd := T.depth_pos (e j)
    have h₁ := T.contact (e j)
    simp only [Function.comp_apply]
    rw [show T.h (e j)-1+1=T.h (e j) by omega, ←neg_sub (T.x (T.left (e j))) (T.x (T.right (e j))),Place.ord_neg]
    exact h₁
  incidence := by
    intro i v h₀
    by_cases hS : v ∈ S
    · apply le_trans _ ((T.incidence ⟨v,hS⟩ (h₀+1) i).trans hK)
      apply card_le_card_of_injOn e
      · intro j hj
        obtain ⟨hij,h⟩ := (mem_filter.mp hj).2
        have hv := congrArg Prod.fst h
        have hdep := congrArg Prod.snd h
        have hp := T.depth_pos (e j)
        refine mem_filter.mpr ⟨mem_univ _, Subtype.ext hv, ?_, hij⟩
        dsimp only [Prod.snd] at hdep; omega
      · exact e.injective.injOn
    · have hnone (j : J) : ¬ ((T.left (e j)=i ∨ T.right (e j)=i) ∧
          ((T.v (e j)).val,T.h (e j)-1)=(v,h₀)) := by
        intro h
        have hv : (T.v (e j)).val = v := congrArg Prod.fst h.2
        exact hS (hv ▸ (T.v (e j)).property)
      simp only [Function.comp_apply,hnone]; simp
  pairCap := by
    intro i t
    apply le_trans _ ((T.pairs i t).trans hP)
    apply card_le_card_of_injOn e
    · intro j hj; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    · exact e.injective.injOn
  layerCap := by
    let g (y : S × ℕ) := (y.1.val,y.2-1)
    have hs : (univ.image fun j:J => ((T.v (e j)).val,T.h (e j)-1)) ⊆
        (univ.image fun c => (T.v c,T.h c)).image g := by
      intro y hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨e j,mem_univ _,rfl⟩,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (T.layers.trans hL))

end ScalarRecords

private lemma card_pull_sigma {B C : Type*} [Fintype B] (P : B → Finset C) (q : B → C → Prop) [∀ b, DecidablePred (q b)]
    [DecidablePred fun c : Σ b, P b => q c.1 c.2.val] :
    (univ.filter (fun c : Σ b, P b => q c.1 c.2.val)).card = ∑ b, ((P b).filter (q b)).card := by
  rw [card_filter, Fintype.sum_sigma]
  apply sum_congr rfl; intro b _
  rw [card_filter, ←sum_coe_sort (P b)]; apply sum_congr rfl
  intro i _; by_cases h : q b i.val <;> simp [h]

namespace Diagram
variable {E : Type*} [Fintype I] [Fintype E]
variable (D : Diagram F I E) (hF : IsFunctionField k F) (S : Finset (Place k F))

abbrev events (s : ℕ) (a : Fin 3) {R : ℕ} := fun l : D.layer S R =>
  D.boundedEvents (fun v : S => placeOrder v.val) s s a l

abbrev recType (R s : ℕ) (a : Fin 3) := Σ l : D.layer S R, D.events S s a l

/-- Exact number of true records in the scalarized family, multiplicity retained. -/
theorem card_recType (R s : ℕ) (a : Fin 3) :
    Fintype.card (D.recType S R s a) = ∑ l : D.layer S R, (D.events S s a l).card := by
  rw [Fintype.card_sigma]; simp

private lemma record_endpoint (R s K : ℕ) (a b : Fin 3) (hab : a ≠ b) (hc : D.PairCap K)
    (v₀ : S) (h i) :
    (univ.filter (fun c : D.recType S R s a => c.1.1 = v₀ ∧ c.1.2.val/2+1=h ∧ D.site c.2.val b=i)).card ≤ 2*(K*s) := by
  let f := D.events (R:=R) S s a
  change (univ.filter (fun c : Σ l, f l => c.1.1=v₀ ∧ c.1.2.val/2+1=h ∧ D.site c.2.val b=i)).card ≤ _
  rw [card_pull_sigma f (fun l e => l.1=v₀ ∧ l.2.val/2+1=h ∧ D.site e b=i), Fintype.sum_prod_type]
  rw [sum_eq_single v₀]
  · have hh := D.bounded_incidence_half (R:=R) (fun v : S => placeOrder v.val) hc s s a b hab v₀ h i
    rw [sum_filter] at hh
    apply le_trans _ hh; apply sum_le_sum; intro t _
    by_cases ht : t.val/2+1=h <;> simp [ht,f]
  · intro v _ hv; simp [hv]
  · simp

/-- One of the six bounded-owner contact families, over **any** chosen active place set and
any finite depth cutoff. Coordinates have now genuinely been regularized in the function
field, and all incidence, pair and occupied-layer constants hold for the resulting data. -/
theorem scalar_records [Infinite k] [IsAlgClosed k] {H K : ℕ} (R s : ℕ) (a : Fin 3)
    (hc : D.PairCap K) (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H) :
    Nonempty (ScalarRecords hF S I (D.recType S R s a) H (4*K*s) (K*(2*H)) (2*(Fintype.card I*H))) := by
  let P := D.events (R:=R) S s a
  let left (c : D.recType S R s a) := D.site c.2.val (a+1)
  let right (c : D.recType S R s a) := D.site c.2.val (a+2)
  let first (l : D.layer S R) := l.1
  let depth (l : D.layer S R) := l.2.val/2+1
  obtain ⟨x,hinj,hht,hreg,horder⟩ := regular_coordinates hF S D.w D.w_inj
  obtain ⟨hzb,_⟩ := site_budgets hF S hz
  obtain ⟨_,hwb⟩ := site_budgets hF S hw
  have hh : a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by fin_cases a <;> decide
  refine ⟨{
    x := x
    inj := hinj
    site_height := fun i => (hht i).trans (hw i)
    regular := fun v => hreg _ v.property
    v := fun c => first c.1
    h := fun c => depth c.1
    left := left
    right := right
    depth_pos := fun _ => Nat.succ_pos _
    distinct := fun c => (D.site_inj c.2.val).ne hh.2.2
    contact := ?_
    incidence := ?_
    pairs := ?_
    layers := ?_ }⟩
  · intro c
    have ht := D.bounded_precision (fun v : S => placeOrder v.val) c.2.property
    exact ht.trans (horder _ (first c.1).property _ _)
  · intro v h i
    let A (c : D.recType S R s a) := first c.1=v ∧ depth c.1=h ∧ left c=i
    let B (c : D.recType S R s a) := first c.1=v ∧ depth c.1=h ∧ right c=i
    have hsplit (c : D.recType S R s a) :
        (first c.1=v ∧ depth c.1=h ∧ (left c=i ∨ right c=i)) ↔ A c ∨ B c := by dsimp [A,B]; tauto
    simp_rw [hsplit]
    rw [filter_or]; apply (card_union_le _ _).trans
    have hA := D.record_endpoint S R s K a (a+1) hh.1 hc v h i
    have hB := D.record_endpoint S R s K a (a+2) hh.2.1 hc v h i
    calc _ ≤ 2*(K*s)+2*(K*s) := add_le_add hA hB
         _ = _ := by ring
  · intro i j
    change (univ.filter (fun c : Σ l, P l => D.site c.2.val (a+1)=i ∧ D.site c.2.val (a+2)=j)).card ≤ _
    rw [card_pull_sigma P (fun _ e => D.site e (a+1)=i ∧ D.site e (a+2)=j)]
    exact D.bounded_pair_total _ hc s s a i j (fun _ => hwb i j)
  · let occ := univ.filter (fun l : D.layer S R => (P l).Nonempty)
    let gh (l : D.layer S R) := (first l,depth l)
    have hmap : (univ.image (fun c : D.recType S R s a => gh c.1)) ⊆ occ.image gh := by
      intro u hu; obtain ⟨c,_,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨c.1,mem_filter.mpr ⟨mem_univ _,⟨c.2.val,c.2.property⟩⟩,rfl⟩
    exact (card_le_card hmap).trans (card_image_le.trans ((D.bounded_layers (R:=R) _ s s a).trans (Nat.mul_le_mul_left 2 hzb)))

/-- One fixed bound covers per-layer endpoint degree, per-pair height multiplicity, and
occupied layers for all six choices of coordinate side and owner slot. -/
def rawCap (K s : ℕ) := 4*(K+1)*(s+1)

/-- The sizeof-one-side statement with a standardized finite-record type. -/
theorem raw_side [Infinite k] [IsAlgClosed k] {H K : ℕ} (R s : ℕ) (a : Fin 3) (hc : D.PairCap K)
    (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H) :
    let count := Fintype.card (D.recType S R s a)
    ∃ T : Erdos104.ScalarContact.Raw hF I (Fin count) H (rawCap K s), T.marks=univ := by
  let C := D.recType S R s a
  obtain ⟨T⟩ := D.scalar_records hF S R s a hc hz hw
  refine ⟨T.toRaw (Fintype.equivFin C).symm ?_ ?_ ?_,rfl⟩
  · dsimp [rawCap]; nlinarith
  · rw [←mul_assoc]; apply Nat.mul_le_mul_right; dsimp [rawCap]; nlinarith
  · rw [←mul_assoc]; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; dsimp [rawCap]; nlinarith

/-- Some single true scalar family carries at least a sixth of the entire contact input to
`short_gauges`. The raw data use natural indices for the records, so this assertion is
independent of the original universe/coding of marks and places. -/
theorem one_raw [Infinite k] [IsAlgClosed k] {H K : ℕ} (s : ℕ) (hc : D.PairCap K)
    (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H) :
    ∃ N : ℕ, D.contacts hF s s ≤ 6*N ∧ ∃ T : Erdos104.ScalarContact.Raw hF I (Fin N) H (rawCap K s),
      T.marks=univ := by
  let S := D.places hF
  let R := D.cutoff hF
  let size (b : Bool × Fin 3) := if b.1 then Fintype.card (D.flip.recType S R s b.2)
    else Fintype.card (D.recType S R s b.2)
  obtain ⟨p,_,hp⟩ := exists_mem_eq_sup univ (f:=size) univ_nonempty
  have hle (q) : size q ≤ size p := (le_sup (f:=size) (mem_univ q)).trans_eq hp
  refine ⟨size p,?_,?_⟩
  · have hh (a : Fin 3) : (∑ l : D.layer S R, ((D.events S s a l).card + (D.flip.events S s a l).card)) ≤
        size p + size p := by
      rw [sum_add_distrib, ←D.card_recType S R s a, ←D.flip.card_recType S R s a]
      exact add_le_add (hle (false,a)) (hle (true,a))
    exact (sum_le_sum fun a _ => hh a).trans (by simp; ring_nf; rfl)
  · rcases p with ⟨b,a⟩; cases b
    · exact D.raw_side hF S R s a hc hz hw
    · exact D.flip.raw_side hF S R s a hc hw hz

/-- Raw scalar sparsity everywhere at a prescribed fixed owner cutoff pays exactly the
geometric input to the finite all-place estimate. -/
theorem contacts_from_raw [Infinite k] [IsAlgClosed k] {H K : ℕ} (s d : ℕ) (hc : D.PairCap K)
    (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H)
    (hsmall : ∀ (N : ℕ) (T : Erdos104.ScalarContact.Raw hF I (Fin N) H (rawCap K s)),
      6*d*T.marks.card ≤ (Fintype.card I)^2*H) : d*D.contacts hF s s ≤ (Fintype.card I)^2*H := by
  obtain ⟨N,hs,T,hT⟩ := D.one_raw hF s hc hz hw
  have h := hsmall N T
  rw [hT,card_univ,Fintype.card_fin] at h
  exact (Nat.mul_le_mul_left d hs).trans (by simpa only [←mul_assoc,Nat.mul_comm d 6] using h)

/-- Final finite black-box implication: the mixed-place quota, and the uniform scalar
contact budget on arbitrary single scalar-coordinate input records, together produce
actual short units on dense `J`. The solver of the scalar problem need not know anything
about marked split-unit diagrams or their two sides and three slots. -/
theorem gauges_of_raw [Infinite k] [IsAlgClosed k] [Nonempty I] (J : Finset E)
    {L m K H s : ℕ} {Q : ℕ → ℕ} (hs : EnvelopeCut Q K L m s) (hq : Monotone Q)
    (hQ : D.HereditaryMixed (D.orders hF) Q) (hn : s < Fintype.card I) (hc : D.PairCap K)
    (hz : ∀ i, height hF (D.z i) ≤ H) (hw : ∀ i, height hF (D.w i) ≤ H) (hH : 0 < H)
    (hden : (Fintype.card I)^2 ≤ L*J.card)
    (hsmall : ∀ (N : ℕ) (T : Erdos104.ScalarContact.Raw hF I (Fin N) H (rawCap K s)),
      24*precisionIndex L m*T.marks.card ≤ (Fintype.card I)^2*H) :
    ∃ B ⊆ J, J.card^2 ≤ 4*K*(Fintype.card I)^2*B.card ∧
      ∃ γ : I → Fˣ, (∀ i, γ i = 1 ∨ ∃ e ∈ J, ∃ f ∈ J, ∃ t : Fin 3,
        γ i = D.gain e t 1 * D.gain f 1 0) ∧
      (∀ i, height hF (γ i : F) ≤ 16*(H:ℤ)) ∧ ∀ e ∈ B, ∀ a b : Fin 3,
        (m+1:ℕ)*height hF (((D.gain e a b)/(γ (D.site e a)/γ (D.site e b))) : F) ≤ H := by
  apply D.short_gauges hF J hs hq hQ hn hc hz hw hH hden
  exact D.contacts_from_raw hF s _ hc hz hw (fun N T => by simpa only [←mul_assoc, Nat.reduceMul] using hsmall N T)

end Diagram
end Erdos104.GaugeLayer
