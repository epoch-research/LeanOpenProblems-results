import Submission.EGThinHeavy
import Submission.EGThinOwners
import Submission.EGThinOrient
import Submission.EGPort

/-! # Weighted port cycles

A bounded-degree host permits a *single* matching test with variable end-list
sizes. List sizes do not enter the price of ownership. A selected circuit
collects constant reciprocal-width charge, independent of the number of scales.
-/

namespace EG.Thin
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

omit [DecidableEq I] [DecidableEq V] in
private theorem arc_hubs (N : I → Finset I) (U : I → Bool → Finset V) (sgn : I → Bool)
    (owner : V → I) (C : Finset V) (P : Finset I)
    (link : ∀ p ∈ P, ∀ q ∈ N p, ∃ h ∈ C, h ∈ U p (!(sgn p)) ∧ h ∈ U q (sgn q) ∧ owner h = q)
    {l r : List I} (hc : List.Forall₂ (fun p q ↦ q ∈ N p) l r) (hl : ∀ p ∈ l, p ∈ P) :
    ∃ b : List V, b.map owner = r ∧ (∀ h ∈ b, h ∈ C) ∧
      List.Forall₂ (fun p h ↦ h ∈ U p (!(sgn p))) l b ∧ List.Forall₂ (fun h q ↦ h ∈ U q (sgn q)) b r := by
  induction hc with
  | nil => exact ⟨[],rfl,by simp,.nil,.nil⟩
  | @cons p q l r h _ ih =>
    obtain ⟨b,ho,hm,h₁,h₂⟩ := ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))
    obtain ⟨a,ha,he,hs,hao⟩ := link p (hl _ List.mem_cons_self) q h
    exact ⟨a::b,by simp [hao,ho],by simpa using And.intro ha hm, .cons he h₁, .cons hs h₂⟩

/-- In addition to the path/hub ratio, `M` bounds each end size and the
number of ends seeing any one hub. The threshold `t` need only be logarithmic
in `K*M`. End lists can be truncated by the caller. All the actual end/hub
witnesses have exactly the type of `EG.port_cycle`'s witnesses. -/
theorem weighted_port (P : Finset I) (B : Finset V) (U : I → Bool → Finset V)
    (d : I → ℕ) (K t M : ℕ) (hK : 0 < K) (hM : 0 < M) (ht : 256 ≤ t)
    (hsize : B.card < K*P.card) (hnum : 4*(8*t*(K*M)) ≤ 4^t)
    (hexp : ((K*M:ℕ):ℝ)^2 ≤ Real.exp ((t:ℝ)/8))
    (hd : ∀ p ∈ P, 16*K*t ≤ d p) (hU : ∀ p ∈ P, ∀ e, U p e ⊆ B ∧ d p ≤ (U p e).card ∧ (U p e).card ≤ M)
    (hfreq : ∀ h, ((P ×ˢ (univ : Finset Bool)).filter fun a ↦ h ∈ U a.1 a.2).card ≤ M) :
    ∃ (sgn : I → Bool) (c : EG.PortCycle P B U sgn),
      (1:ℝ) ≤ (2048*(K:ℝ)) * ∑ p ∈ c.paths.toFinset, (d p : ℝ)⁻¹ := by
  classical
  let L := fun p ↦ U p false ∪ U p true
  obtain ⟨Q,hQP,C,hCB,owner,hQ,hstay,hown,capacity⟩ := capped_owners P B L K hsize
    (fun p hp ↦ union_subset (hU _ hp false).1 (hU _ hp true).1)
  have sC (p : I) (hp : p ∈ Q) (e : Bool) : U p e ⊆ C := by
    cases e
    · exact subset_union_left.trans (hstay p hp)
    · exact subset_union_right.trans (hstay p hp)
  let J := Q ×ˢ (univ : Finset Bool)
  let W := fun (a : I × Bool) ↦ (U a.1 a.2).image owner
  have witness (a : I × Bool) (q : I) : q ∈ W a → ∃ h, h ∈ U a.1 a.2 ∧ owner h = q := mem_image.mp
  let pick := fun a q ↦ if z : q ∈ W a then some (Classical.choose (witness a q z)) else none
  have pick_ok (a : I × Bool) (q : I) (hq : q ∈ W a) :
      ∃ h, pick a q = some h ∧ h ∈ U a.1 a.2 ∧ owner h = q :=
    ⟨_,dif_pos hq,Classical.choose_spec (witness a q hq)⟩
  let A := fun a ↦ (W a).filter fun q ↦ ∃ h ∈ pick a q, h ∈ U q true
  have wind (a : I × Bool) (ha : a ∈ J) : d a.1 ≤ K*(W a).card :=
    (hU a.1 (hQP (mem_product.mp ha).1) a.2).2.1.trans (image_capacity owner C K capacity (sC a.1 (mem_product.mp ha).1 a.2))
  have wQ (a : I × Bool) (ha : a ∈ J) : W a ⊆ Q := by
    intro q hq; obtain ⟨h,hh,rfl⟩ := witness a q hq
    exact (hown h (sC _ (mem_product.mp ha).1 _ hh)).1
  have wfreq (q : I) : (J.filter fun a ↦ q ∈ W a).card ≤ K*M := by
    let F := C.filter fun h ↦ owner h = q
    let S := fun h ↦ (P ×ˢ (univ : Finset Bool)).filter fun a ↦ h ∈ U a.1 a.2
    have hs : (J.filter fun a ↦ q ∈ W a) ⊆ F.biUnion S := by
      intro a ha; obtain ⟨haJ, haw⟩ := mem_filter.mp ha
      obtain ⟨h,hh,ho⟩ := witness a q haw
      have haQ := (mem_product.mp haJ).1
      exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨sC _ haQ _ hh,ho⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hQP haQ,mem_univ _⟩,hh⟩⟩
    calc _ ≤ _ := (card_le_card hs).trans card_biUnion_le
         _ ≤ ∑ _h ∈ F, M := sum_le_sum fun h _ ↦ hfreq h
         _ ≤ _ := by simp; exact Nat.mul_le_mul_right M (capacity q)
  obtain ⟨z,_,hz⟩ := orient_fraction Q J W A t (K*M) (by omega) (by positivity) hnum wQ (by
    intro a ha; apply Nat.le_of_mul_le_mul_left (c := K) _ hK
    calc _ = 16*K*t := by ring
         _ ≤ _ := (hd a.1 (hQP (mem_product.mp ha).1)).trans (wind a ha)) (fun q _ ↦ wfreq q)
  let sgn := fun p ↦ decide (p ∈ z)
  let req := fun p ↦ (p,!(sgn p))
  let N := fun p ↦ EG.Port.matchesOn (W (req p)) (A (req p)) z
  have rJ (p : I) (hp : p ∈ Q) : req p ∈ J := mem_product.mpr ⟨hp,mem_univ _⟩
  have Nsub (p : I) : N p ⊆ W (req p) := filter_subset ..
  have deg (p : I) (hp : p ∈ Q) : d p ≤ (16*K)*(N p).card := calc
    _ ≤ _ := wind _ (rJ p hp)
    _ ≤ _ := Nat.mul_le_mul_left K (hz _ (rJ p hp))
    _ = _ := by dsimp only [N]; ring
  have ld (p : I) (hp : p ∈ Q) : t ≤ (N p).card :=
    Nat.le_of_mul_le_mul_left ((hd p (hQP hp)).trans (deg p hp)) (by positivity)
  obtain ⟨l,hn,hm,hat,hs⟩ := heavy_dicycle Q N (K*M) t hQ (by exact_mod_cast ht) hexp (by
    intro p hp; refine ⟨(Nsub p).trans (wQ _ (rJ p hp)), by exact_mod_cast ld p hp, ?_⟩
    calc _ ≤ _ := (card_le_card (Nsub p)).trans card_image_le
         _ ≤ M := (hU p (hQP hp) _).2.2
         _ ≤ _ := Nat.le_mul_of_pos_left _ hK) (by
    intro q; apply le_trans _ (wfreq q)
    apply card_le_card_of_injOn req
    · intro p hp; exact mem_filter.mpr ⟨rJ p (mem_filter.mp hp).1, Nsub p (mem_filter.mp hp).2⟩
    · intro a _ b _ he; exact congrArg Prod.fst he)
  have link (p : I) (hp : p ∈ Q) (q : I) (hq : q ∈ N p) :
      ∃ h ∈ C, h ∈ U p (!(sgn p)) ∧ h ∈ U q (sgn q) ∧ owner h = q := by
    obtain ⟨h,he,hu,ho⟩ := pick_ok _ q (Nsub p hq)
    have hh := sC p hp (!(sgn p)) hu
    have ha : q ∈ A (req p) ↔ h ∈ U q true := by simp [A, Nsub p hq, he]
    have hi : h ∈ U q false ∪ U q true := ho ▸ (hown h hh).2
    have agree := (mem_filter.mp hq).2
    refine ⟨h,hh,hu,?_,ho⟩
    by_cases hqz : q ∈ z
    · simpa [sgn,hqz] using ha.mp (agree.mp hqz)
    · simpa [sgn,hqz] using (mem_union.mp hi).resolve_right (fun ht' ↦ hqz (agree.mpr (ha.mpr ht')))
  obtain ⟨b,ho,hb,h₁,h₂⟩ := arc_hubs N U sgn owner C Q link hat hm
  have hbnd : b.Nodup := List.Nodup.of_map owner (by rw [ho]; simpa using hn)
  let c : EG.PortCycle P B U sgn := ⟨l,b,hn,hbnd,fun p hp ↦ hQP (hm p hp),fun h hh ↦ hCB (hb h hh),h₁,h₂⟩
  refine ⟨sgn,c,?_⟩
  change (1:ℝ) ≤ (2048*K) * ∑ p ∈ l.toFinset, ((d p):ℝ)⁻¹
  have hle : (∑ p ∈ l.toFinset, ((N p).card:ℝ)⁻¹) ≤ ∑ p ∈ l.toFinset, (16*(K:ℝ))*((d p):ℝ)⁻¹ := by
    apply sum_le_sum; intro p hp
    have hq := hm p (List.mem_toFinset.mp hp)
    have hdp : 0 < (d p:ℝ) := by exact_mod_cast (show 0 < d p from (by positivity : 0 < 16*K*t).trans_le (hd p (hQP hq)))
    have hnp : 0 < ((N p).card:ℝ) := by exact_mod_cast (show 0 < (N p).card from (by omega : 0 < t).trans_le (ld p hq))
    have hde : (d p:ℝ) ≤ (16*(K:ℝ))*((N p).card:ℝ) := by exact_mod_cast deg p hq
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hnp hdp]; linarith
  rw [← mul_sum] at hle; nlinarith [hs.trans hle]

end EG.Thin
