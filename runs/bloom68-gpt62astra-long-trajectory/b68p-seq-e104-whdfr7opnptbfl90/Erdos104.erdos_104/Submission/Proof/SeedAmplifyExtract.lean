import Submission.Proof.SeedAmplifyHits

/-! Asymmetric extraction with arbitrary lists and a fixed matching demand t.
One child-selection per extraction; references are selected after the children.
Each successive reference batch avoids both partners of previously paid marks. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

structure Matching (w : Wires) (p : ℂ) (L R : Finset ℂ) (t : ℕ) (J : Finset ℂ) : Prop where
  sub : J ⊆ L
  count : J.card = t
  apart : (J : Set ℂ).PairwiseDisjoint (opp w p)
  paid : ∀ h ∈ J, (ends w p h).2 ∈ R

private theorem refs {T : Table} {k : ℕ} {u δ : ℝ} (hk : 0 < k) (hu : 0 < u) (hδ : 0 < δ)
    (hn : 0 < vol T) (P : Finset ℂ) (hp : P ⊆ T.pins) (L : ℂ → Finset ℂ)
    (sub : ∀ p ∈ P, L p ⊆ star T p) (size : ∀ p ∈ P, u*k/2 ≤ ((L p).card : ℝ)) :
    ∃ R ⊆ T.pins, ∃ E ⊆ P, (R.card : ℝ)*k ≤ (4/(u*δ))*vol T ∧
      (P.card : ℝ) ≤ E.card + δ*vol T ∧ ∀ p ∈ E, ∃ h ∈ L p, (ends T.w p h).2 ∈ R := by
  let f (p h : ℂ) := (ends T.w p h).2
  let r (p y : ℂ) := y ∈ (L p).image (f p)
  let row := fun p => @Finset.bipartiteAbove ℂ ℂ r T.pins p (fun y => Classical.propDecidable (r p y))
  have K : 0 < (k:ℝ) := by exact_mod_cast hk
  have rows (p : ℂ) (h : p ∈ P) : (row p).Nonempty ∧
      ((u*k/4)/(vol T))*T.pins.card ≤ ((row p).card : ℝ) := by
    have eq : row p = (L p).image (f p) := by
      ext y; simp only [row,bipartiteAbove,mem_filter]; refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
      obtain ⟨h',hh,rfl⟩ := mem_image.mp hy
      exact opp_pin (sub p h hh) (mem_ends (sub p h hh)).2
    rw [eq,div_mul_cancel₀ _ hn.ne']
    have e : ((L p).card : ℝ) ≤ 2*((L p).image (f p)).card := by
      exact_mod_cast image_ends (sub p h) (f p) (fun x hx => (mem_ends (sub p h hx)).2)
    have lo : u*k/4 ≤ (((L p).image (f p)).card : ℝ) := by linarith [size p h]
    exact ⟨card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < u*k/4).trans_le lo)),lo⟩
  obtain ⟨R,hR,E,hE,cost,miss,h⟩ := cover T.pins r P (ρ := (u*k/4)/vol T) (mul_pos hδ hn) (by positivity) rows
  refine ⟨R,hR,E,hE,?_,miss,?_⟩
  · have eq : ((u*k/4)/vol T)*(δ*vol T) = k*(u*δ)/4 := by field_simp
    rw [eq] at cost
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hu hδ)]
    linarith only [cost,show (P.card : ℝ) ≤ vol T from Nat.cast_le.mpr (card_le_card hp)]
  · intro p hp; obtain ⟨y,hy,hm⟩ := h p hp; obtain ⟨h,hh,rfl⟩ := mem_image.mp hm
    exact ⟨h,hh,hy⟩

/-- Robust references for t disjoint pairs. Losing an old partner blocks at
most two actual marks. Do not sample the two ends independently. -/
private theorem match_refs {T : Table} {k : ℕ} {u δ : ℝ} (hk : 0 < k) (hu : 0 < u) (hδ : 0 < δ)
    (hn : 0 < vol T) (P : Finset ℂ) (hp : P ⊆ T.pins) (L : ℂ → Finset ℂ)
    (sub : ∀ p ∈ P, L p ⊆ star T p) (size : ∀ p ∈ P, u*k ≤ ((L p).card : ℝ))
    (t : ℕ) (ht : 8*(t:ℝ) ≤ u*k) :
    ∃ R ⊆ T.pins, ∃ E ⊆ P, (R.card : ℝ)*k ≤ t*(4/(u*δ)*vol T) ∧
      (P.card : ℝ) ≤ E.card + t*(δ*vol T) ∧ ∀ p ∈ E, ∃ J, Matching T.w p (L p) R t J := by
  induction t with
  | zero =>
    exact ⟨∅,empty_subset _,P,Subset.rfl,by simp,by simp,fun _ _ => ⟨∅,empty_subset _,rfl,by simp,by simp⟩⟩
  | succ t ih =>
    push_cast at ht ⊢
    obtain ⟨R,hR,E,hE,cost,miss,hs⟩ := ih (by linarith)
    choose! J hJ using hs
    let used (p : ℂ) := (J p).biUnion (opp T.w p)
    let L' (p : ℂ) := (L p).filter fun h => Disjoint (opp T.w p h) (used p)
    have sub' (p : ℂ) (he : p ∈ E) : L' p ⊆ star T p := (filter_subset ..).trans (sub p (hE he))
    have size' (p : ℂ) (he : p ∈ E) : u*k/2 ≤ ((L' p).card : ℝ) := by
      have m := hJ p he
      have card : (used p).card ≤ (J p).card*2 := card_biUnion_le_card_mul _ _ _ fun h hh => by
        rw [(ends_spec (sub p (hE he) (m.sub hh))).2]; exact card_insert_le .. |>.trans (by simp)
      rw [m.count] at card
      have hb := (blocked (L p) (used p) (sub p (hE he))).trans (Nat.mul_le_mul_left 2 card)
      have eq := card_filter_add_card_filter_not (s := L p) (fun h => Disjoint (opp T.w p h) (used p))
      have nc : (L p).card ≤ (L' p).card + 4*t := by dsimp only [L']; omega
      have z : ((L p).card : ℝ) ≤ (L' p).card + 4*(t:ℝ) := by exact_mod_cast nc
      linarith only [ht,z,size p (hE he)]
    obtain ⟨R',hR',E',hE',c',m',cert⟩ := refs hk hu hδ hn E (hE.trans hp) L' sub' size'
    refine ⟨R ∪ R',union_subset hR hR',E',hE'.trans hE,?_,?_,?_⟩
    · have z : ((R ∪ R').card : ℝ) ≤ R.card + (R'.card : ℝ) := by exact_mod_cast card_union_le R R'
      linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg k),cost,c']
    · linarith only [miss,m']
    · intro p he; obtain ⟨h,h',hh⟩ := cert p he
      obtain ⟨hl,hd⟩ := mem_filter.mp h'; have m := hJ p (hE' he)
      have dis (j : ℂ) (hj : j ∈ J p) : Apart T.w p h j := hd.mono_right (subset_biUnion_of_mem (opp T.w p) hj)
      have fresh : h ∉ J p := fun hj => disjoint_left.mp (dis h hj) (mem_ends (sub p (hE (hE' he)) hl)).1
        (mem_ends (sub p (hE (hE' he)) hl)).1
      refine ⟨insert h (J p),insert_subset hl m.sub,by rw [card_insert_of_notMem fresh,m.count],?_,?_⟩
      · rw [coe_insert]; exact m.apart.insert (fun j hj _ => dis j hj)
      · intro j hj; rcases mem_insert.mp hj with rfl | hj
        · exact mem_union_right _ hh
        · exact mem_union_left _ (m.paid j hj)

/-- One asymmetric extraction on a designated list at each target. H is a
constant-size family, R an O(n/k) set, and successes use genuinely matched
opposite pairs in usable(H) × R. -/
theorem extract {T : Table} {d a b B δ : ℝ} {k : ℕ} {F : Finset Table}
    (hd : 0 < d) (ha : 0 < a) (hB : 0 < B) (hk : 0 < k) (hn : 0 < vol T) (hδ : 0 < δ)
    (D : Dense T d) (P : T.Packs T.pins.card k a b B (d^2/128) F)
    (O : Table → Finset ℂ) (homit : ∀ U ∈ F, ((U.pins \ O U).card : ℝ) ≤ hitRate d a B*k)
    (V : Finset ℂ) (hV : V ⊆ T.pins) (L : ℂ → Finset ℂ)
    (sub : ∀ p ∈ V, L p ⊆ star T p) (off : ∀ p ∈ V, d*vol T/2 ≤ ((L p).card : ℝ))
    (t : ℕ) (ht : 8*(t:ℝ) ≤ hitRate d a B*k) :
    ∃ H ⊆ F, ∃ R ⊆ T.pins, ∃ E ⊆ V, (H.card : ℝ) ≤ 1/(childRate d a B*δ) ∧
      (R.card : ℝ)*k ≤ t*(4/(hitRate d a B*δ)*vol T) ∧
      (V.card : ℝ) ≤ E.card + (t+1:ℝ)*(δ*vol T) ∧
      ∀ p ∈ E, ∃ J, Matching T.w p (tickets T p (L p) (H.biUnion O)) R t J := by
  let u := hitRate d a B
  let ρ := childRate d a B
  have hu : 0 < u := by dsimp [u,hitRate]; positivity
  have hρ : 0 < ρ := by dsimp [ρ,childRate]; positivity
  let hits (p : ℂ) (U : Table) := u*k ≤ ((tickets T p (L p) (O U)).card : ℝ)
  obtain ⟨H,hH,A,hA,cost,miss,supply⟩ := cover F hits V (mul_pos hδ hn) hρ
    (fun p hp => many_hits hd ha hB hk hn D P O homit p (L p) (sub p hp) (off p hp))
  let L' := fun p => tickets T p (L p) (H.biUnion O)
  have size' (p : ℂ) (hp : p ∈ A) : u*k ≤ ((L' p).card : ℝ) := by
    obtain ⟨U,hU,hit⟩ := supply p hp
    apply hit.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro h hh; obtain ⟨hm,hy⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hm,mem_biUnion.mpr ⟨U,hU,hy⟩⟩
  obtain ⟨R,hR,E,hE,ref,lost,cert⟩ := match_refs hk hu hδ hn A (hA.trans hV) L'
    (fun p hp => (filter_subset ..).trans (sub p (hA hp))) size' t ht
  refine ⟨H,hH,R,hR,E,hE.trans hA,?_,ref,by linarith only [miss,lost],cert⟩
  apply (le_div_iff₀ (mul_pos hρ hδ)).mpr
  apply le_of_mul_le_mul_right (a := vol T) _ hn
  linarith only [cost,show (V.card : ℝ) ≤ vol T from Nat.cast_le.mpr (card_le_card hV)]

end
end SeedAmplify
