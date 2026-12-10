import Submission.F96LeafLaw
import Submission.F96OrdinaryWall

/-! # Uniform terminal packets for the ordinary redraw recursion

The menu uses the original true center marks, not a new population of three-walks.
We discard alternates and choose a nondiameter orientation only on the *parent*.
Having done this once, a single polynomial-size hit set, formed before all terminal
blocks, works at each arbitrary sufficiently large width. Only paired sparsity with
a qualitative threshold (at a chosen local precision) is used here.
-/
noncomputable section
namespace Erdos104.F96OrdinaryLeaf
open F96Cleanup F96Cleanup.Stars PinTable F96Packet F96KST F96BadLabels F96WallPower F96OrdinaryWall Finset
open Classical in
attribute [local instance] propDecidable

def LocalTwins {E : Type*} (D : Stars E) (U : ℕ → ℕ) : Prop := ∀ H ⊆ D.es, ∀ N j : ℕ, 0 < j →
  U j ≤ N → (H.image D.a).card ≤ N → (H.image D.b).card ≤ N → (H.image D.c).card ≤ N →
  InjTwinCap (D.restrict H) (N^2/j)

variable {E : Type*} {D : Stars E}

private def padded (L M s : ℕ) := 202+2*L+(M+1)+s

def cutoff (U : ℕ → ℕ) (L M s : ℕ) : ℕ := let p := padded L M s; (p+U (p^36))*p^10

theorem hit_at_width {U : ℕ → ℕ} {L M s k : ℕ} {H : Finset E} (hH : H ⊆ D.es) (G : D.Certified)
    (alt : AltCap D M) (twin : LocalTwins D U) (hs : 0 < s) (hk : cutoff U L M s ≤ k) (W : Finset ℂ)
    (width : W.card ≤ L*k) (pins : H.image D.b ⊆ W) (ha : (H.image D.a).card ≤ L*k)
    (hc : (H.image D.c).card ≤ L*k) (mass : k^2 ≤ L*H.card) : (H ∩ Hit D s W).Nonempty := by
  let p := padded L M s
  let h := p^10
  let t := k / h
  have hp : 202 ≤ p := by dsimp [p,padded]; omega
  have hp' : 0 < p := by omega
  have hh : 0 < h := pow_pos hp' _
  have ht : p+U (p^36) ≤ t := (Nat.le_div_iff_mul_le hh).2 hk
  have ht' : 0 < t := by omega
  have h2 : k ≤ 2*(t*h) := by
    have hadd := Nat.div_add_mod' k h
    have rem := (Nat.mod_lt k hh).le.trans (Nat.le_mul_of_pos_left h ht')
    change t*h+k%h = k at hadd
    omega
  have bound : L*k ≤ p*(t*h) := by
    have hLp : 2*L ≤ p := by dsimp [p,padded]; omega
    calc L*k ≤ L*(2*(t*h)) := Nat.mul_le_mul_left _ h2
         _ = (2*L)*(t*h) := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ hLp
  have ncap : L*k ≤ t*p^11 := bound.trans_eq (by dsimp [h]; ring)
  have A := Actual.of_certified G
  have y := alt.on_subset hH
  have jpos : 0 < p^36 := pow_pos hp' _
  have threshold : U (p^36) ≤ t*p^11 := (show U (p^36) ≤ t by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos hp' _))
  have cap := twin H hH (t*p^11) _ jpos threshold (ha.trans ncap) ((card_le_card pins).trans (width.trans ncap)) (hc.trans ncap)
  have bad := bad_le_of_precision (A.on_subset hH) y hp (by dsimp [p,padded]; omega) (show p ≤ t by omega)
    (ha.trans ncap) (hc.trans ncap) cap
  apply hit_of_moment D hH hs pins
  apply moment_of_quota (G.restrict hH) ((A.loads alt).restrict hH) hp (k := t*h) rfl (by omega)
    (by dsimp [p,padded] at ht; omega) (by dsimp [p,padded] at ht; omega) _ (ha.trans bound) (hc.trans bound) bad
  exact (Nat.pow_le_pow_left (Nat.div_mul_le_self k h) 2).trans (mass.trans (Nat.mul_le_mul_right _ (by dsimp [p,padded]; omega)))

theorem packetTest_of_certified {U : ℕ → ℕ} {s L M B} (G : D.Certified) (alt : AltCap D M)
    (twin : LocalTwins D U) (hs : 0 < s) (common : CommonCap D s B) :
    PacketTest D.es D.a D.b D.c L (3*s) (2*B) (cutoff U L M s) := by
  intro A read anchor init tag k hk X size
  classical
  let marks (v : A) := Hit D s ((X v).image read)
  let hit := init.biUnion marks
  have sub : hit ⊆ D.es := by
    intro e he; obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
    exact Hit_subset D s _ hv
  have ab : ABCap D := fun a b => ((Actual.of_certified G).pair_caps a b).1
  have hsize : hit.card ≤ 2*B*init.card*(L*k)^(3*s) := by
    have each (v : A) (hv : v ∈ init) : (marks v).card ≤ 2*B*(L*k)^(3*s) :=
      (card_Hit_le D common ab _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_image_le.trans (size v hv)) _))
    exact (card_biUnion_le.trans (sum_le_card_nsmul init _ _ each)).trans_eq (by change init.card*(2*B*(L*k)^(3*s)) = _; ring)
  refine ⟨hit,sub,hsize,?_⟩
  intro S hS W hW ha hc addr mass dict
  have pin : S.image D.b ⊆ W.image read := by
    apply image_subset_iff.mpr
    intro e he
    exact (tag e (hS he)).1 ▸ mem_image_of_mem read (addr e he)
  obtain ⟨e,mem⟩ := hit_at_width hS G alt twin hs hk (W.image read) (card_image_le.trans hW) pin ha hc mass
  obtain ⟨he,hh⟩ := mem_inter.mp mem
  exact ⟨e,mem_inter.mpr ⟨he,mem_biUnion.mpr ⟨anchor e,(tag e (hS he)).2,
    Hit_mono D (image_subset_image (dict e he)) s hh⟩⟩⟩

private theorem orient (es : Finset E) (a b c q : E → ℂ)
    (stars : ∀ e ∈ es, ordinary (a e) (b e) (c e) (q e)) :
    ∃ P ⊆ es, ∃ u v : E → ℂ, ((u=a ∧ v=c) ∨ (u=c ∧ v=a)) ∧ es.card ≤ 2*P.card ∧
      (∀ e ∈ P, ordinary (u e) (b e) (v e) (q e)) ∧ ∀ e ∈ P, q e ≠ u e+b e-q e := by
  let A := es.filter (fun e => q e ≠ a e+b e-q e)
  let B := es.filter (fun e => ¬ q e ≠ a e+b e-q e)
  have sum : A.card+B.card = es.card := card_filter_add_card_filter_not _
  by_cases h : es.card ≤ 2*A.card
  · exact ⟨A,filter_subset ..,a,c,Or.inl ⟨rfl,rfl⟩,h,fun e he => stars e (mem_filter.mp he).1,fun _ he => (mem_filter.mp he).2⟩
  · refine ⟨B,filter_subset ..,c,a,Or.inr ⟨rfl,rfl⟩,by omega,?_,?_⟩
    · intro e he
      obtain ⟨⟨h1,h2,h3⟩,x,y,z⟩ := stars e (mem_filter.mp he).1
      exact ⟨⟨h3.symm,h2.symm,h1.symm⟩,z,y,x⟩
    · intro e he trans
      have eq := not_not.mp (mem_filter.mp he).2
      apply (stars e (mem_filter.mp he).1).1.2.1
      linear_combination trans - eq

theorem gate {C d : ℕ} (trim : RawTrim) (twin : CenterLaw C d) : LeafGate := by
  obtain ⟨s,B,hs,_,rect⟩ := exists_commonCap
  refine ⟨3*s,fun j => ?_⟩
  obtain ⟨N,M,prune⟩ := trim (4*j)
  let U (i : ℕ) := C*(i+1)^d
  refine ⟨N,2*(B*(M+2)),fun L => cutoff U L M s,?_⟩
  intro E es a b c q n hn ha hb hc hi stars big
  obtain ⟨P,sub,u,v,orient',half,good,nd⟩ := orient es a b c q stars
  have lim (f : E → ℂ) := card_le_card (image_subset_image (f := f) sub)
  have huv : (P.image u).card ≤ n ∧ (P.image v).card ≤ n := by
    rcases orient' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨(lim _).trans ha,(lim _).trans hc⟩
    · exact ⟨(lim _).trans hc,(lim _).trans ha⟩
  let D : Stars E := ⟨P,u,b,v,q,fun e => u e+b e-q e⟩
  have A : Actual D := Actual.of_dist (fun e he => (good e he).1) (fun e he => (good e he).2) (fun _ _ => rfl) (hi.mono sub)
  have G : D.Certified := Certified.of_alternate A.genuine nd (fun _ he => A.other he) (hi.mono sub)
  obtain ⟨H,hH,cost,load⟩ := prune P u b v q n hn huv.1 ((lim _).trans hb) huv.2 (hi.mono sub) G.genuine
  have alt : AltCap (D.restrict H) M := load
  have G' : (D.restrict H).Certified := G.restrict hH
  have law : LocalTwins (D.restrict H) U := twin.powered _
  have common := rect (D.restrict H) G' ((A.on_subset hH).loads alt).bc (pinLoad_of_global G' alt)
  have pack (L) : PacketTest H u b v L (3*s) (2*(B*(M+2))) (cutoff U L M s) :=
    packetTest_of_certified G' alt law hs common
  refine ⟨H,hH.trans sub,?_,fun L => ?_⟩
  · have hh := congrArg ((4*j)*·) (card_sdiff_add_card_eq_card hH)
    rw [Nat.mul_add] at hh
    nlinarith only [hh,cost,Nat.mul_le_mul_left j half,big]
  · rcases orient' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pack L
    · exact PacketTest.swapFree (pack L)

end Erdos104.F96OrdinaryLeaf
end
