import Submission.Chain.LongLight

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Removing bad windows and peeling end-pair and one-deleted-end fibers.
The degree threshold can depend on the avoidance budget; the output mass
coefficient does not. Single-end operations compose for simultaneous flags. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

/-- Negligible shorter types cost little mass even after extending to a full
path. Choose all the cutoffs before testing amplitude at length `j`. -/
theorem negligible_windows {W : World} {G j} (hs : AllSmall W G (j-1)) (hb : W.Bounded G)
    (o : Bool) (C : ℕ) : ∃ M : Cut, ∀ᶠ i in W.u.toFilter,
      C*((paths (G i) j o) \ admiss (G i) o M j).card ≤ W.n i*W.d i^j := by
  let N := (j+1)*(j+1)
  let c := C*N*(W.K+1)^j
  have chooseM (t b) : ∃ m, 2≤t → t<j → ∀ᶠ i in W.u.toFilter,
      c*(amps (pathForm t) (G i) b m).card ≤ W.n i*W.d i^t := by
    by_cases h : 2≤t ∧ t<j
    · obtain ⟨m,hm⟩ := hs t h.1 (by omega) b c
      refine ⟨m,fun _ _ ↦ ?_⟩; filter_upwards [hm] with i hi; simpa using hi.le
    · exact ⟨0,fun ht ht' ↦ (h ⟨ht,ht'⟩).elim⟩
  choose M hM using chooseM
  have hall : ∀ᶠ i in W.u.toFilter, ∀ v : Fin (j+1) × Bool, 2≤v.1.val → v.1.val<j →
      c*(amps (pathForm v.1.val) (G i) v.2 (M v.1.val v.2)).card ≤ W.n i*W.d i^v.1.val := by
    apply Filter.eventually_all.mpr; intro v; by_cases h : 2≤v.1.val ∧ v.1.val<j
    · exact (hM _ _ h.1 h.2).mono fun _ hi _ _ ↦ hi
    · exact Eventually.of_forall fun _ h₁ h₂ ↦ (h ⟨h₁,h₂⟩).elim
  refine ⟨M,?_⟩; filter_upwards [hall,hb] with i hM hb
  let H := G i; let d := W.d i; let n := W.n i
  let I := range (j+1) ×ˢ range (j+1)
  let bad (v : ℕ × ℕ) := (paths H j o).filter fun f ↦ 2≤v.2 ∧ v.2<j ∧ v.1+v.2≤j ∧
    Ample (pathForm v.2) H (phase v.1 o) (M v.2 (phase v.1 o)) (window v.1 v.2 f)
  have cover : paths H j o \ admiss H o M j ⊆ I.biUnion bad := by
    intro f hf; obtain ⟨hr,hn⟩ := mem_sdiff.mp hf
    simp only [admiss,tested,mem_filter,hr,true_and,not_forall,not_not] at hn
    obtain ⟨a,t,ht,htj,hat,h⟩ := hn
    exact mem_biUnion.mpr ⟨(a,t),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
      mem_filter.mpr ⟨hr,ht,by omega,hat,h⟩⟩
  obtain ⟨v,hv,hm⟩ := exists_max_image I (fun v ↦ (bad v).card)
    ⟨(0,0),mem_product.mpr ⟨by simp,by simp⟩⟩
  have hbad := (card_le_card cover).trans (union_bound I bad hm)
  have hc : I.card=N := by simp [I,N]
  rw [hc] at hbad
  apply (Nat.mul_le_mul_left C hbad).trans
  by_cases he : (bad v).Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp he]
  obtain ⟨f,hf⟩ := he; obtain ⟨_,ht,htj,hat,_⟩ := mem_filter.mp hf
  let t := v.2; let a := v.1; let b := phase a o
  let A := amps (pathForm t) H b (M t b)
  have count : (bad v).card ≤ A.card*(W.K*d)^(j-t) := fiber_upper _ (window a t) A
    (fun f hf ↦ mem_filter.mpr ⟨window_row (row_fits (mem_filter.mp hf).1) hat,(mem_filter.mp hf).2.2.2.2⟩)
    (fun g _ ↦ window_count hat hb.2 (filter_subset ..) g)
  have mass : c*A.card ≤ n*d^t := hM (⟨t,by dsimp [t]; omega⟩,b) ht htj
  have hp : W.K^(j-t) ≤ (W.K+1)^j := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..))
  calc
    _ ≤ C*(N*(A.card*(W.K*d)^(j-t))) := Nat.mul_le_mul_left C (Nat.mul_le_mul_left N count)
    _ = C*N*W.K^(j-t)*A.card*d^(j-t) := by rw [mul_pow]; ring
    _ ≤ c*A.card*d^(j-t) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
    _ ≤ (n*d^t)*d^(j-t) := Nat.mul_le_mul_right _ mass
    _ = _ := by rw [mul_assoc,← pow_add,show t+(j-t)=j by dsimp [t]; omega]

def slot (j : ℕ) (far : Bool) : ℕ := if far then j else 0

def deleted (j : ℕ) (far : Bool) := window (if far then 0 else 1) (j-1)

theorem deleted_agree {j f g far} (eq : deleted j far f = deleted j far g) :
    ∀ a≤j, a≠slot j far → f a=g a := by
  intro a ha hn; cases far
  · have ha' : a≠0 := hn; have h1 : a-1≤j-1 := by omega
    have h2 : 1+(a-1)=a := by omega
    simpa [deleted,window,h1,h2] using congrFun eq (a-1)
  · have ha' : a≠j := hn; have h1 : a≤j-1 := by omega
    simpa [deleted,window,h1] using congrFun eq a

structure Robust (H : Host) (j : ℕ) (o : Bool) (w : ℕ) (T : Finset Lab) : Prop where
  rows : T ⊆ paths H j o
  middle : ∀ f∈T, ∀ Q : Finset ℕ, Q.card≤w → ∃ g∈T, ends j g = ends j f ∧
    ∀ a, 0<a → a<j → g a ∉ Q
  reend : ∀ f∈T, ∀ far (Q : Finset ℕ), Q.card≤w → ∃ g∈T, g (slot j far) ∉ Q ∧
    ∀ a≤j, a ≠ slot j far → g a=f a

/-- The two single-end operations also refresh both ends off the same set,
without changing any interior slot or spending a larger avoidance budget. -/
theorem Robust.both {H j o w T} (h : Robust H j o w T) (hj : 0<j) {f} {Q : Finset ℕ}
    (hf : f∈T) (hQ : Q.card≤w) : ∃ g∈T, g 0∉Q ∧ g j∉Q ∧
      ∀ a, 0<a → a<j → g a=f a := by
  obtain ⟨u,hu,h₀,hu'⟩ := h.reend f hf false Q hQ
  obtain ⟨g,hg,hj',hg'⟩ := h.reend u hu true Q hQ
  have e₀ := hg' 0 (Nat.zero_le _) (show 0≠slot j true from Nat.ne_of_lt hj)
  exact ⟨g,hg,e₀ ▸ h₀,hj',fun a ha ht ↦ (hg' a ht.le ht.ne).trans (hu' a ht.le ha.ne')⟩

private def KTy : Option Bool → Type
  | none => ℕ × ℕ
  | some _ => Lab
private noncomputable instance instKeyDec : (i : Option Bool) → DecidableEq (KTy i)
  | none => inferInstanceAs (DecidableEq (ℕ × ℕ))
  | some _ => inferInstanceAs (DecidableEq Lab)
private def key (j : ℕ) : (i : Option Bool) → Lab → KTy i
  | none => ends j
  | some b => deleted j b

theorem peel_paths {H j o M A w m D} (hj : 2≤j) (hD : ∀ x, (H.nb x).card≤D)
    (cap : ∀ t≤j-1, ∀ b z, (fiber (lit H b M t) (ends t) z).card ≤ A) :
    let S := admiss H o M j ∩ amps (pathForm j) H o m
    let B := (j+1)*(w*A^2)+1
    ∃ T, Robust H j o w T ∧ S.card ≤ T.card + B*(S.image (ends j)).card +
      2*(w+1)*(H.verts.card*D^(j-1)) := by
  intro S B
  let wt : Option Bool → ℕ := fun i ↦ i.elim B (fun _ ↦ w+1)
  obtain ⟨T,sub,cost,thick⟩ := peel_keys KTy S (key j) wt
  have ha : T ⊆ admiss H o M j := sub.trans inter_subset_left
  have hr : T ⊆ paths H j o := ha.trans (filter_subset ..)
  refine ⟨T,⟨hr,?_,?_⟩,?_⟩
  · intro f hf Q hQ
    let E := fiber T (ends j) (ends j f)
    have hl : B≤E.card := thick f hf none
    obtain ⟨g,hg,hq⟩ := miss_of_large (I:=Ioo 0 j) (S:=E) (Q:=Q) (c:=A^2) (by
      intro a h x _; apply le_trans _ (split_cap (M:=M) (o:=o) (x:=x) (n:=j-1) (mem_Ioo.mp h) le_rfl cap (ends j f)); apply card_le_card
      intro g hg; obtain ⟨hg,ex⟩ := mem_filter.mp hg; obtain ⟨hg,ee⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha hg,ee⟩,ex⟩) (by
        exact lt_of_le_of_lt (Nat.mul_le_mul (show (Ioo 0 j).card≤j+1 by simp;omega) (Nat.mul_le_mul_right _ hQ)) hl)
    exact ⟨g,(mem_filter.mp hg).1,(mem_filter.mp hg).2,fun a hp hl ↦ hq a (mem_Ioo.mpr ⟨hp,hl⟩)⟩
  · intro f hf far Q hQ
    let E := fiber T (deleted j far) (deleted j far f)
    have hl : w+1≤E.card := thick f hf (some far)
    by_contra! bad
    have hc : E.card ≤ Q.card := by
      apply card_le_card_of_injOn (fun g ↦ g (slot j far))
      · intro g hg; obtain ⟨hg,eq⟩ := mem_filter.mp hg
        by_contra h; obtain ⟨a,haj,hn,ne⟩ := bad g hg h; exact ne (deleted_agree eq a haj hn)
      · intro g hg v hv eq
        obtain ⟨hg,eg⟩ := mem_filter.mp hg; obtain ⟨hv,ev⟩ := mem_filter.mp hv
        funext a; by_cases h : a≤j
        · by_cases e : a=slot j far
          · exact e ▸ eq
          exact deleted_agree (eg.trans ev.symm) a h e
        · exact (row_off (hr hg) (by simpa using h)).trans (row_off (hr hv) (by simpa using h)).symm
    omega
  · have hd (b : Bool) : (S.image (deleted j b)).card ≤ H.verts.card*D^(j-1) := by
      apply (card_le_card (t:=paths H (j-1) (phase (if b then 0 else 1) o)) ?_).trans (path_cap hD)
      intro g hg; obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      exact window_row (row_fits (mem_filter.mp (mem_inter.mp hf).1).1) (by split <;> omega)
    simp only [Fintype.sum_option,Fintype.sum_bool,wt,Option.elim,key] at cost
    have h₁ := Nat.mul_le_mul_left (w+1) (hd true); have h₂ := Nat.mul_le_mul_left (w+1) (hd false)
    apply cost.trans
    calc _ ≤ T.card + (B*(S.image (ends j)).card + (_ + _)) := Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add h₁ h₂) _) _
         _ = _ := by ring

/-- Uniformly positive mass of an internally closed class for any fixed
avoidance budget. No assertion of amplitude preservation under restriction. -/
theorem robust_mass {W : World} {H j op} (hj : 3≤j) (hb : W.Bounded H)
    (hs : AllSmall W H (j-1)) (hp : ¬W.Negl H (pathForm j) op) :
    ∃ C : ℕ, ∀ w, ∀ᶠ i in W.u.toFilter, ∃ T, Robust (H i) j op w T ∧
      W.n i*W.d i^j ≤ C*T.card := by
  unfold World.Negl at hp; simp only [not_forall,not_exists] at hp; obtain ⟨c,hc⟩ := hp
  let C := c+1
  obtain ⟨M,hm⟩ := negligible_windows hs hb op (4*C)
  obtain ⟨A,cap⟩ := lit_cap M (j-1)
  refine ⟨4*C,?_⟩; intro w
  let B := (j+1)*(w*A^2)+1
  let m := 4*C*B*W.K^j
  have raw : ∀ᶠ i in W.u.toFilter, W.n i*W.d i^j ≤ C*(amps (pathForm j) (H i) op m).card := by
    filter_upwards [Ultrafilter.eventually_not.mpr (hc m)] with i hi
    rw [path_edges_card] at hi
    exact (not_lt.mp hi).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
  filter_upwards [raw,hm,hb,W.d_top.eventually_ge_atTop (4*C*(2*(w+1))*W.K^(j-1))] with i raw bad hb hd
  let G := H i; let n := W.n i; let d := W.d i; let S := admiss G op M j ∩ amps (pathForm j) G op m
  let R := amps (pathForm j) G op m
  obtain ⟨T,hT,cost⟩ := peel_paths (m:=m) (w:=w) (by omega : 2≤j) hb.2 (cap G)
  refine ⟨T,hT,?_⟩
  have sum : R.card ≤ S.card + (paths G j op \ admiss G op M j).card := by
    apply (card_le_card (t:=S ∪ (paths G j op \ admiss G op M j)) ?_).trans (card_union_le ..)
    intro f hf; by_cases ht : f∈admiss G op M j
    · exact mem_union_left _ (mem_inter.mpr ⟨ht,hf⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hf).1,ht⟩)
  have hc := fiber_lower (paths G j op) (ends j) (S.image (ends j)) (m:=m) (by
    intro z hz; obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    exact raw_fiber (by omega) (mem_filter.mp (mem_inter.mp hf).2).2)
  have hroot : 4*C*(B*(S.image (ends j)).card) ≤ n*d^j := by
    by_cases hz : W.K^j=0
    · have hz' := path_cap (o:=op) (j:=j) hb.2; rw [mul_pow,hz,zero_mul,mul_zero] at hz'
      have se := card_le_card (s:=S) (t:=paths G j op) (inter_subset_left.trans (filter_subset ..))
      change (paths G j op).card ≤ 0 at hz'
      have he : S=∅ := card_eq_zero.mp (by omega); simp [he]
    apply Nat.le_of_mul_le_mul_right (c:=W.K^j) _ (Nat.pos_of_ne_zero hz)
    calc _ = (S.image (ends j)).card*m := by dsimp only [m]; ring
         _ ≤ G.verts.card*(W.K*d)^j := hc.trans (path_cap hb.2)
         _ ≤ n*(W.K*d)^j := Nat.mul_le_mul_right _ hb.1
         _ = _ := by rw [mul_pow]; ring
  have hend : 4*C*(2*(w+1)*(G.verts.card*(W.K*d)^(j-1))) ≤ n*d^j := by
    calc _ ≤ 4*C*(2*(w+1)*(n*(W.K*d)^(j-1))) := by gcongr; exact hb.1
         _ = (4*C*(2*(w+1))*W.K^(j-1))*(n*d^(j-1)) := by rw [mul_pow]; ring
         _ ≤ d*(n*d^(j-1)) := Nat.mul_le_mul_right _ hd
         _ = n*d^j := by rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega)]
  change n*d^j ≤ C*R.card at raw
  change 4*C*(paths G j op \ admiss G op M j).card ≤ n*d^j at bad
  change S.card ≤ T.card + B*(S.image (ends j)).card + 2*(w+1)*(G.verts.card*(W.K*d)^(j-1)) at cost
  nlinarith only [raw,bad,hroot,hend,Nat.mul_le_mul_left (4*C) sum,Nat.mul_le_mul_left (4*C) cost]

end
end SC.Long
