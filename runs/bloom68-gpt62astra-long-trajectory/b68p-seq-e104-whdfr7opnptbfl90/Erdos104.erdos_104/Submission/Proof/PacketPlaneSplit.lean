import Submission.Proof.PacketPlaneMixed

/-! # The all-split endgame
The two translated left directions recover each other algebraically from their
difference by circle intersection. The resulting independent difference planes
already give an isotropic pole; a distance-four wall is not necessary here. -/
namespace Audit104.PacketPlane
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
open IntermediateField ChordDivisor RectangleIncidence Finset Set
open scoped ComplexConjugate Classical
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ}

private theorem graph_real {a : Pin P} (stab : ∀ z∈k, conj z∈k) (nc : a.Nonconstant) {h l : k}
    (ha : OnUnit a.p a.q h l) : (l:ℂ)=conj (h:ℂ) ∧ ‖a.pt-h‖=1 := by
  have e : OnUnit a.pt (conj a.pt) h l := by rw [← a.dual]; exact congrArg Subtype.val ha
  let h' : k := ⟨conj (l:ℂ),stab _ l.2⟩; let l' : k := ⟨conj (h:ℂ),stab _ h.2⟩
  have ee : OnUnit a.pt (conj a.pt) h' l' := by
    change (a.pt-conj (l:ℂ))*(conj a.pt-conj (h:ℂ))=1
    change (a.pt-(h:ℂ))*(conj a.pt-(l:ℂ))=1 at e
    simpa only [map_mul,map_sub,map_one,RCLike.conj_conj,mul_comm] using congrArg (starRingEnd ℂ) e
  have ht : Transcendental k a.pt := fun H ↦ a.trans nc ((isAlgebraic_algHom_iff P.val P.val.injective).mp H)
  have eql : (l:ℂ) = conj (h:ℂ) := congrArg Subtype.val (center_unique ht e ee).2
  refine ⟨eql,?_⟩
  change (a.pt-(h:ℂ))*(conj a.pt-(l:ℂ))=1 at e
  rw [eql,← map_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,show (1:ℂ) = ((1:ℝ):ℂ) from rfl,Complex.ofReal_inj] at e
  nlinarith [norm_nonneg (a.pt-(h:ℂ))]

omit [IsAlgClosed k] in
/-- Two independently clocked unit directions have plane-generic difference,
including when the two fixed centers of the original circles coincide. -/
theorem difference_plane {a b : ℂ} (h : AlgebraicIndependent k ![a,b]) (o u : k)
    (au : ‖a-o‖=1) (bu : ‖b-u‖=1) :
    let d := (a-(o:ℂ))-(b-(u:ℂ)); AlgebraicIndependent k ![d,conj d] := by
  intro d
  have ne : (0:ℂ) ≠ d := by
    intro e; apply second_free h
    have eq : b = a - o + u := by dsimp [d] at e; linear_combination e
    rw [eq]; exact ((isAlgebraic_algebraMap (AdjoinSimple.gen k a)).sub ((isAlgebraic_algebraMap o).tower_top _)).add ((isAlgebraic_algebraMap u).tower_top _)
  let A := acl k (range ![d,conj d])
  have : IsAlgClosed A := (algebraicClosure.isAlgClosure (adjoin k _) ℂ).isAlgClosed
  have hd : Holds A.toSubfield d := ⟨subset_acl _ ⟨0,rfl⟩,subset_acl _ ⟨1,rfl⟩⟩
  have hh : Holds A.toSubfield (a-o) := closed_chord A.toSubfield (by simp [Holds]) hd ne (by simpa using (norm_sub_rev (o:ℂ) a).trans au) (by simpa [d] using (norm_sub_rev (u:ℂ) b).trans bu)
  apply independent_of_acl h
  intro i; fin_cases i
  · exact (sub_add_cancel a (o:ℂ)) ▸ A.add_mem hh.1 (A.algebraMap_mem o)
  · have eq : b = (a-o)-d+u := by dsimp [d]; ring
    exact eq ▸ A.add_mem (A.sub_mem hh.1 hd.1) (A.algebraMap_mem u)

namespace Array
variable (D : Array P Q Z) [IsAlgClosed P] [IsAlgClosed Q]

private theorem sibling_of_split (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k) {i}
    (a : (D.a i).Nonconstant) (b : (D.b i).Nonconstant) (split : D.h i∈D.K) (nh : D.h i∉k) :
    ∃ o : k, ‖(D.a i).pt-o‖=1 ∧ ‖(D.b i).pt-o‖=1 ∧ D.h i=(D.a i).pt+(D.b i).pt-o := by
  obtain ⟨A,B⟩ := D.curves_of_split ii a b split
  obtain ⟨o,l,ha,hb⟩ := D.shared_of_split stab ii a b A B split
  obtain ⟨_,ea⟩ := graph_real stab a ha
  obtain ⟨_,eb⟩ := graph_real stab b hb
  let z := (D.a i).pt; let v := (D.b i).pt; let H := D.h i
  have HH (x h c : ℂ) (e : ‖x-h‖=1) : ((x-c)-(h-c))*((conj x-conj c)-(conj h-conj c))=1 := by simpa using dual_unit e
  rcases centers_from_zero (show z-(o:ℂ)≠v-o from fun he ↦ D.proper.ab i (sub_left_inj.mp he)) (dual_unit ea) (dual_unit eb)
    (HH z H o (D.proper.au i)) (HH v H o (D.proper.bu i)) with done|alt
  · exact (nh (show H∈k by rw [sub_eq_zero.mp done.1]; exact o.2)).elim
  · refine ⟨o,ea,eb,?_⟩; change H=z+v-o; linear_combination alt.1

/-- With nonconstant pins, a plane decoration and a fully split packet force
an actual *constant site*. -/
theorem fixed_of_split (stab : ∀ z∈k, conj z∈k) (ii : Complex.I∈k)
    (na : ∀ i, (D.a i).Nonconstant) (nb : ∀ i, (D.b i).Nonconstant)
    (cp : D.c.Plane) (tc : Transcendental k D.c.p) (all : Holds D.K D.c.pt ∧ ∀ i, Holds D.K (D.h i)) : ∃ i, D.h i∈k := by
  by_contra! nh
  choose o oa ob e using fun i ↦ D.sibling_of_split stab ii (na i) (nb i) (all.2 i).1 (nh i)
  let i : Fin 7 := 0; let j : Fin 7 := 1
  have ne : i≠j := by decide
  have curves t := D.curves_of_split ii (na t) (nb t) (all.2 t).1
  have ij := D.curve_pair_free cp tc ne (curves i).1 (curves j).1
  have hi := (pair_indep ((D.a i).trans (na i)) ij).map' (f := P.val) P.val.injective
  have left := difference_plane (k := k) (a := (D.a i).pt) (b := (D.a j).pt) (by
    convert hi using 1; funext l; fin_cases l <;> rfl) (o i) (o j) (oa i) (oa j)
  let s := ((D.a i).p-algebraMap k P (o i))-((D.a j).p-algebraMap k P (o j))
  let r := ((D.a i).q-algebraMap k P (⟨_,stab _ (o i).2⟩ : k))-((D.a j).q-algebraMap k P (⟨_,stab _ (o j).2⟩ : k))
  have vk (q:k) : algebraMap k ℂ q = (q:ℂ) := rfl
  have bar : (r:ℂ)=conj (s:ℂ) := by simp [r,s,(D.a i).dual,(D.a j).dual,vk]
  have hsr : AlgebraicIndependent k ![s,r] := AlgebraicIndependent.of_comp P.val (by
    convert left using 1; funext l; fin_cases l; rfl; exact bar)
  let t := (D.b j).p-(D.b i).p; let w := (D.b j).q-(D.b i).q
  have swapped := D.swap.curve_pair_free cp tc ne (curves i).2 (curves j).2
  have ht : Transcendental k t := by
    intro alg; apply swapped; change IsAlgebraic k⟮(D.b i).p⟯ (D.b j).p
    have e' : (D.b j).p=t+(D.b i).p := by simp [t]
    rw [e']; exact (alg.tower_top _).add (isAlgebraic_algebraMap (AdjoinSimple.gen k _))
  have ns := plane_nonsquare (s := s) (t := t) (r := r) (w := w) D.xy (hsr.transcendental 0) ht
    (Or.inl (fun H ↦ second_free hsr (mem_acl.mp H)))
  have dif : D.h i-D.h j=(s:ℂ)-t := by rw [e,e]; dsimp [s,t,Pin.pt]; simp only [vk]; ring
  have dif' := congrArg (starRingEnd ℂ) dif
  have vbar : conj (t:ℂ)=(w:ℂ) := by simp [t,w,(D.b i).dual,(D.b j).dual]
  rw [map_sub,map_sub,← bar,vbar] at dif'
  have rt := root_sq (D.proper.sites.ne ne) ((norm_sub_rev ..).trans (D.proper.cu i)) ((norm_sub_rev ..).trans (D.proper.cu j))
  unfold disc at rt; rw [dif,dif'] at rt
  have mem := (root_mem_iff (K := D.K) ((P⊔Q).algebraMap_mem (⟨_,ii⟩ : k)) (all.2 i).1 (all.2 j).1 (D.proper.sites.ne ne)).mpr all.1.1
  refine ns ⟨⟨_,mem⟩,Subtype.ext ?_⟩
  change (P⊔Q).val (chord s r t w) = _; rw [chord_value]; change _ = root _ _ _ * root _ _ _; simpa only [sq] using rt.symm

end Array
end
end Audit104.PacketPlane
